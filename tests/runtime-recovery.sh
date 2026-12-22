#!/usr/bin/env bash
# Exercise correction and resubmission on one real MCP connection.
set -euo pipefail
repo=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
bash "$repo/tests/support/fixture.sh" check
root=$(mktemp -d "$MIMIR_TEST_ROOT/recovery.XXXXXXXX")
{
    printf '\377\n'
    printf '%s\n' \
        '{"jsonrpc":"2.0","id":"duplicate","method":"tools/call","params":{"name":"insert_belief","arguments":{"probability":0.2,"probability":0.8}}}' \
        '{"jsonrpc":"2.0","method":"tools/call","params":{"name":"insert_pattern","arguments":{"situation":"must not be stored","approach":"reject a missing request id","success_rate":0.5,"project":"admission-fixture"}}}' \
        '{"jsonrpc":"2.0","id":"missing","method":"tools/call","params":{"name":"get_belief","arguments":{}}}' \
        '{"jsonrpc":"2.0","id":"wrong","method":"tools/call","params":{"name":"list_beliefs","arguments":{"limti":1}}}' \
        '{"jsonrpc":"2.0","id":"zero","method":"tools/call","params":{"name":"pending_experiences","arguments":{"limit":0}}}' \
        '{"jsonrpc":"2.0","id":"boolean","method":"tools/call","params":{"name":"pending_experiences","arguments":{"limit":false}}}' \
        '{"jsonrpc":"2.0","id":"unknown","method":"tools/call","params":{"name":"list_belief","arguments":{}}}' \
        '{"jsonrpc":"2.0","id":"tools","method":"tools/list"}' \
        '{"jsonrpc":"2.0","id":"corrected","method":"tools/call","params":{"name":"list_beliefs","arguments":{}}}' \
        '{"jsonrpc":"2.0","id":"check-no-write","method":"tools/call","params":{"name":"list_patterns","arguments":{"project":"admission-fixture"}}}'
} > "$root/requests.jsonl"
"$MIMIR_TEST_MCP" < "$root/requests.jsonl" > "$root/replies.jsonl" 2> "$root/stderr"
jq -se 'length == 11 and .[0].error.code == -32700 and .[1].error.code == -32700 and (.[1].error.message | contains("probability")) and .[2].error.code == -32600' "$root/replies.jsonl" >/dev/null
assert_correction() {
    jq -se --arg id "$1" --arg field "$2" --arg code "$3" '
        map(select(.id == $id))[0].result.content[0].text | fromjson |
        .status == "needs_correction" and .path == [$field] and
        .fault.path == .path and .fault.code == $code and
        .fault.message == .reason and (.next_action | length > 0)
    ' "$root/replies.jsonl" >/dev/null
}
assert_correction missing id malformed_input
assert_correction wrong limti malformed_input
# PublicRequest.positive distinguishes a numeric range error from a type error.
assert_correction zero limit invalid_number
assert_correction boolean limit malformed_input
jq -se '
    (map(select(.id == "unknown"))[0].result.content[0].text | fromjson |
        .status == "needs_correction" and .tool == "list_belief" and
        (has("path") | not) and (has("fault") | not) and (.next_action | contains("tools/list"))) and
    (map(select(.id == "tools"))[0].result.tools | any(.name == "list_beliefs"))
' "$root/replies.jsonl" >/dev/null
jq -se 'map(select(.id == "corrected"))[0] | has("result") and (.result.content[0].text | fromjson | type == "array")' "$root/replies.jsonl" >/dev/null
jq -se 'map(select(.id == "check-no-write"))[0].result.content[0].text | fromjson | length == 0' "$root/replies.jsonl" >/dev/null
printf 'Real MCP connection survived invalid input and accepted the corrected request.\n'
for binary in "$MIMIR_TEST_MIMIR" "$MIMIR_TEST_MCP"; do
    name=${binary##*/}
    printf '%s\n' '{"texts":["fixture"],"batch_size":0,"download_key":"abc"}' > "$root/$name-worker.json"
    if "$binary" --mimir-local-embedding-worker < "$root/$name-worker.json" > "$root/$name-worker.stdout" 2> "$root/$name-worker.stderr"; then
        echo 'Private embedding worker accepted an invalid zero batch size' >&2
        exit 1
    else
        printf '%s\n' "$?" > "$root/$name-worker.exit"
    fi
    grep -Fq 'batch_size must be positive' "$root/$name-worker.stderr"
done
printf 'Both binaries reached the owned embedding entrypoint without configuration or a model download.\n'

# A client disconnect mid-request abandons the in-flight call: the server
# exits without a reply and the uncommitted operation leaves nothing behind.
# The learning advisory lock (store/learning.rs) blocks record_experience
# inside the call for as long as the lock holder runs.
psql "host=$MIMIR_HOST port=$MIMIR_PORT user=$MIMIR_USER dbname=$MIMIR_DBNAME" \
    -c 'SELECT pg_advisory_xact_lock(671942183), pg_sleep(30)' > /dev/null 2>&1 &
lock_holder=$!
for ((attempt = 0; attempt < 50; attempt++)); do
    held=$(psql "host=$MIMIR_HOST port=$MIMIR_PORT user=$MIMIR_USER dbname=$MIMIR_DBNAME" \
        -tAc "SELECT COUNT(*) FROM pg_locks WHERE locktype = 'advisory' AND granted")
    [[ $held == 1 ]] && break
    sleep 0.2
done
[[ ${held:-0} == 1 ]] || { echo 'Advisory lock fixture was not acquired' >&2; exit 1; }
mkfifo "$root/disconnect-in" "$root/disconnect-out"
"$MIMIR_TEST_MCP" < "$root/disconnect-in" > "$root/disconnect-out" 2> "$root/disconnect-err" &
server=$!
exec 9> "$root/disconnect-in"
exec 8< "$root/disconnect-out"
printf '%s\n' \
    "{\"jsonrpc\":\"2.0\",\"id\":\"blocked\",\"method\":\"tools/call\",\"params\":{\"name\":\"record_experience\",\"arguments\":{\"experience\":{\"project\":\"disconnect-fixture\",\"problem\":\"blocked experience\",\"conditions\":[\"connection interrupted\"],\"decision\":\"observe\",\"reasoning\":\"verify recovery\",\"expectation\":\"completed\",\"observation\":\"connection lost\",\"outcome\":\"failure\",\"lesson\":\"read back before retry\",\"applicability\":\"interrupted connections\",\"evidence\":[{\"type\":\"failure\",\"operation\":\"save\",\"error\":\"disconnect\",\"diagnostic\":\"socket closed\"}]},\"expected_revision\":0}}}" \
    >&9
# EOF drains requests. Wait for the blocked call, then disconnect both pipes.
for ((attempt = 0; attempt < 50; attempt++)); do
    waiting=$(psql "host=$MIMIR_HOST port=$MIMIR_PORT user=$MIMIR_USER dbname=$MIMIR_DBNAME" \
        -tAc "SELECT COUNT(*) FROM pg_locks WHERE locktype = 'advisory' AND NOT granted AND objid = 671942183")
    [[ $waiting == 1 ]] && break
    sleep 0.2
done
[[ ${waiting:-0} == 1 ]] || { echo 'MCP call never waited for the fixture lock' >&2; exit 1; }
exec 9>&-
exec 8<&-
for ((attempt = 0; attempt < 100; attempt++)); do
    kill -0 "$server" 2>/dev/null || break
    sleep 0.1
done
if kill -0 "$server" 2>/dev/null; then
    echo 'MCP server kept running after its client disconnected mid-request' >&2
    kill "$server" 2>/dev/null || true
    exit 1
fi
wait "$server"
printf 'The server abandoned the blocked call and exited after the disconnect.\n'
# Terminate the fixture backend deterministically (a plain client kill can
# leave the lock held while the server notices the dead connection), then
# wait until the advisory lock is actually gone before verifying, so the
# fresh retry is not blocked by the dead fixture.
psql "host=$MIMIR_HOST port=$MIMIR_PORT user=$MIMIR_USER dbname=$MIMIR_DBNAME" \
    -c "SELECT pg_terminate_backend(pid) FROM pg_locks WHERE locktype = 'advisory' AND granted" \
    > /dev/null 2>&1 || true
for ((attempt = 0; attempt < 50; attempt++)); do
    held=$(psql "host=$MIMIR_HOST port=$MIMIR_PORT user=$MIMIR_USER dbname=$MIMIR_DBNAME" \
        -tAc "SELECT COUNT(*) FROM pg_locks WHERE locktype = 'advisory' AND granted")
    [[ ${held:-1} == 0 ]] && break
    sleep 0.2
done
[[ ${held:-1} == 0 ]] || { echo 'Advisory lock fixture was not released' >&2; exit 1; }
# Check the fixture project for any row left by the abandoned create.
recorded=$(psql "host=$MIMIR_HOST port=$MIMIR_PORT user=$MIMIR_USER dbname=$MIMIR_DBNAME" \
    -tAc "SELECT count(*) FROM mimir_experiences WHERE project='disconnect-fixture'")
[[ $recorded == 0 ]] || { echo 'Abandoned request was committed' >&2; exit 1; }
printf '%s\n' \
    "{\"jsonrpc\":\"2.0\",\"id\":\"verify-retry\",\"method\":\"tools/call\",\"params\":{\"name\":\"record_experience\",\"arguments\":{\"experience\":{\"project\":\"disconnect-fixture\",\"problem\":\"blocked experience\",\"conditions\":[\"connection interrupted\"],\"decision\":\"observe\",\"reasoning\":\"verify recovery\",\"expectation\":\"completed\",\"observation\":\"connection lost\",\"outcome\":\"failure\",\"lesson\":\"read back before retry\",\"applicability\":\"interrupted connections\",\"evidence\":[{\"type\":\"failure\",\"operation\":\"save\",\"error\":\"disconnect\",\"diagnostic\":\"socket closed\"}]},\"expected_revision\":0}}}" \
    > "$root/disconnect-verify.jsonl"
"$MIMIR_TEST_MCP" < "$root/disconnect-verify.jsonl" > "$root/disconnect-verify-out" 2> "$root/disconnect-verify-err"
jq -se \
    '.[0].result.content[0].text | fromjson | .revision == 1 and
     (.experience.id | type == "string" and length > 0)' \
    "$root/disconnect-verify-out" > /dev/null
printf 'The abandoned request left no partial write and the fresh retry succeeded.\n'

receipt=$(jq -er '.result.content[0].text | fromjson' "$root/disconnect-verify-out")
saved_id=$(jq -er '.experience.id' <<< "$receipt")
jq -cn --arg id "$saved_id" '{jsonrpc:"2.0",id:"read",method:"tools/call",
    params:{name:"get_experience",arguments:{id:$id}}}' > "$root/experience-read.jsonl"
"$MIMIR_TEST_MCP" < "$root/experience-read.jsonl" > "$root/experience-read.stdout" 2> "$root/experience-read.stderr"
jq -e --arg id "$saved_id" '.result.content[0].text | fromjson |
    .revision == 1 and .experience.id == $id' "$root/experience-read.stdout" > /dev/null
jq -cn --argjson receipt "$receipt" '{jsonrpc:"2.0",id:"correct",method:"tools/call",
    params:{name:"record_experience",arguments:{expected_revision:$receipt.revision,
    experience:($receipt.experience.proposal | .id=$receipt.experience.id | .decision = "observe again")}}}' > "$root/experience-correct.jsonl"
"$MIMIR_TEST_MCP" < "$root/experience-correct.jsonl" > "$root/experience-correct.stdout" 2> "$root/experience-correct.stderr"
jq -e --arg id "$saved_id" '.result.content[0].text | fromjson |
    .revision == 2 and .experience.id == $id and .experience.action == "observe again"' \
    "$root/experience-correct.stdout" > /dev/null
printf 'The returned experience UUID worked for lookup and correction through MCP.\n'

# Lose PostgreSQL while the MCP stdio connection remains open.
(
    container=$(jq -er .container "$MIMIR_TEST_ROOT/fixture.json")
    admin=(docker exec "$container" psql -U postgres -v ON_ERROR_STOP=1)
    lock_pid=
    restore_access() {
        "${admin[@]}" -d postgres -c "ALTER DATABASE \"$MIMIR_DBNAME\" ALLOW_CONNECTIONS true"
    }
    query_fixture() {
        "${admin[@]}" -d "$MIMIR_DBNAME" -tAqc "$1"
    }
    cleanup_recovery() {
        restore_access
        if [[ -n $lock_pid ]]; then
            query_fixture "SELECT pg_terminate_backend($lock_pid, 5000)"
        fi
    }
    trap cleanup_recovery EXIT

    coproc RECOVERY { exec timeout 60s "$MIMIR_TEST_MCP" 2>"$root/database-loss.stderr"; }
    server=$RECOVERY_PID
    input_pipe=${RECOVERY[1]}
    output_pipe=${RECOVERY[0]}
    exec {request_fd}>&"$input_pipe" {reply_fd}<&"$output_pipe"
    exec {input_pipe}>&- {output_pipe}<&-

    send() {
        jq -cn --arg id "$1" --arg name "$2" --argjson arguments "$3" \
            '{jsonrpc:"2.0", id:$id, method:"tools/call", params:{name:$name, arguments:$arguments}}' >&"$request_fd"
    }
    receive() {
        local id=$1 reply
        IFS= read -r -t 8 reply <&"$reply_fd"
        printf '%s\n' "$reply" >> "$root/database-loss.jsonl"
        jq -e --arg id "$id" '.id == $id' <<< "$reply" >/dev/null
        jq -er '.result.content[0].text' <<< "$reply"
    }
    request() {
        send "$1" list_beliefs '{}'
        receive "$1"
    }

    request before | jq -e 'type == "array"' >/dev/null
    "${admin[@]}" -d postgres -c "ALTER DATABASE \"$MIMIR_DBNAME\" ALLOW_CONNECTIONS false"
    "${admin[@]}" -d postgres -c "SELECT pg_terminate_backend(pid, 5000) FROM pg_stat_activity WHERE datname = '$MIMIR_DBNAME'"
    request unavailable | jq -e '.status == "needs_input" and
        .next_action == "Resubmit the request after the database is available. The tool did not run."' >/dev/null
    restore_access
    request recovered | jq -e 'type == "array"' >/dev/null

    # Block an actual write after dispatch and kill only its waiting backend.
    # The server must report uncertainty and must not launch a second attempt.
    query_fixture 'SELECT pg_advisory_xact_lock(671942183), pg_sleep(30)' >"$root/database-loss-lock.log" 2>&1 &
    lock_command=$!
    lock_query="SELECT pid FROM pg_locks WHERE locktype = 'advisory' AND classid = 0 AND objid = 671942183
        AND objsubid = 1 AND database = (SELECT oid FROM pg_database WHERE datname = current_database())"
    wait_for_lock() {
        local condition=$1 pid
        for ((attempt = 0; attempt < 50; attempt++)); do
            pid=$(query_fixture "$lock_query AND $condition") || return
            if [[ $pid =~ ^[0-9]+$ ]]; then
                printf '%s\n' "$pid"
                return
            fi
            sleep 0.1
        done
        printf 'Database fixture did not observe the expected advisory lock\n' >&2
        return 1
    }
    lock_pid=$(wait_for_lock granted)
    send interrupted record_experience '{
        "experience": {"project": "database-loss-fixture", "problem": "blocked experience", "conditions": ["connection interrupted"], "decision": "observe", "reasoning": "verify recovery", "expectation": "completed", "observation": "connection lost", "outcome": "failure", "lesson": "read back before retry", "applicability": "interrupted connections", "evidence": [{"type": "failure", "operation": "save", "error": "disconnect", "diagnostic": "socket closed"}]},
        "expected_revision": 0
    }'
    blocked_pid=$(wait_for_lock 'NOT granted')
    [[ $lock_pid != "$blocked_pid" ]]
    [[ $(query_fixture "SELECT pg_terminate_backend($blocked_pid, 5000)") == t ]]
    receive interrupted | jq -e '.status == "needs_input" and
        .next_action == "The tool may have changed stored data. Verify its outcome before resubmitting."' >/dev/null
    [[ $(query_fixture "SELECT count(*) FROM mimir_experiences WHERE project = 'database-loss-fixture'") == 0 ]]
    request after_interruption | jq -e 'type == "array"' >/dev/null
    [[ $(query_fixture "SELECT pg_terminate_backend($lock_pid, 5000)") == t ]]
    lock_pid=
    wait "$lock_command" || true
    trap - EXIT
    exec {request_fd}>&-
    wait "$server"
    printf 'The same MCP process recovered after PostgreSQL returned and reported a lost write reply without replaying it.\n'
)
