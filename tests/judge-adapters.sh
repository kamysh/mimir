#!/usr/bin/env bash
set -euo pipefail

repo="$(cd "$(dirname "$0")/.." && pwd)"
bash "$repo/tests/support/fixture.sh" check
base="$(mktemp -d "$MIMIR_TEST_ROOT/adapters.XXXXXXXX")"
bin="$MIMIR_TEST_MIMIR"
mcp="$MIMIR_TEST_MCP"
export MIMIR_ADAPTER_FIXTURE_ROOT="$base"
mkdir -p "$base/bin"
rustc --edition=2021 tests/judge_process_fixture.rs -o "$base/judge-process-fixture"

cat > "$base/bin/fake-harness" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
kind="$(basename "$0")"
has() { local x; for x in "$@"; do [[ "$x" == "$needle" ]] && return 0; done; return 1; }
if [[ " $* " == *" --help "* ]]; then
    if [[ "${MIMIR_JUDGE_FIXTURE_MODE:-}" == incompatible ]]; then
        printf '%s\n' '--print'
        exit 0
    fi
    if [[ "$kind" == codex ]]; then
        printf '%s\n' '--ignore-user-config --ignore-rules --ephemeral --sandbox --output-schema --output-last-message --json --skip-git-repo-check --model --config'
    else
        printf '%s\n' '--print --restricted --tools --strict-mcp-config --mcp-config --disable-slash-commands --no-session-persistence --output-format --json-schema --permission-mode --permission-prompts --settings --model'
    fi
    exit 0
fi
if [[ "${MIMIR_JUDGE_FIXTURE_MODE:-}" == incompatible ]]; then
    touch "$MIMIR_ADAPTER_FIXTURE_ROOT/incompatible-invoked-model"
    exit 9
fi
if [[ "$kind" == codex ]]; then
    for needle in exec --ignore-user-config --ignore-rules --ephemeral --sandbox --output-schema --output-last-message --json --skip-git-repo-check --model; do has "$@"; done
    needle='model_reasoning_effort="high"'; has "$@"
elif [[ "$kind" == claude ]]; then
    for needle in --print --restricted --tools --strict-mcp-config --mcp-config --disable-slash-commands --no-session-persistence --output-format --json-schema --permission-mode --permission-prompts --settings --model; do has "$@"; done
fi
payload="$(cat)"
if [[ -f "$MIMIR_ADAPTER_FIXTURE_ROOT/failing-source" ]]; then
    selected=$(jq -er '.experience.experience.id' <<< "$payload")
    printf '%s\n' "$selected" >> "$MIMIR_ADAPTER_FIXTURE_ROOT/attempt-order"
    if [[ $selected == "$(<"$MIMIR_ADAPTER_FIXTURE_ROOT/failing-source")" ]]; then exit 7; fi
fi
jq -e 'all(.tools[]; .name!="review_experience")' <<<"$payload" >/dev/null
if jq -e 'any(.tools[]; .name=="prepare_review")' <<<"$payload" >/dev/null; then
    reply="$(jq -c '.experience as $row |
        {message:{kind:"call",name:"prepare_review",arguments_json:({
          expected_review_revision:$row.review_revision,
          review:{experience_id:$row.experience.id,experience_revision:$row.revision,
           reviewer:"fixture",rationale:"Prepared for operator approval",decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"restored",situation:"adapter check",approach:"verify after recovery"}]}}|tojson)},following_messages:[]}' <<<"$payload")"
else
    jq -e '(.instructions|contains("changes_json")) and
        all(.response_schema.properties.message.anyOf[]; .properties.kind.enum!=["question"]) and
        (.example.message.changes_json|fromjson|.decision=="accept" and .evidence_index==0) and
        any(.response_schema.properties.message.anyOf[]; .properties.kind.enum==["review"])' <<<"$payload" >/dev/null
    reply='{"message":{"kind":"review","rationale":"Fixture review of isolated observation","changes_json":"{\"decision\":\"accept\",\"evidence_index\":0,\"candidates\":[{\"kind\":\"pattern\",\"key\":\"adapter\",\"situation\":\"adapter check\",\"approach\":\"verify the result\"}]}"},"following_messages":[]}'
fi
if [[ ${MIMIR_JUDGE_FIXTURE_MODE:-} == discard ]]; then
    reply='{"message":{"kind":"review","rationale":"No independent observation","changes_json":"{\"decision\":\"reject\"}"},"following_messages":[]}'
fi
if [[ "$kind" == claude ]]; then
    jq -cn --argjson reply "$reply" '{is_error:false,structured_output:$reply}'
elif [[ "$kind" == codex ]]; then
    args=("$@")
    for ((i=0; i<${#args[@]}; i++)); do
        if [[ "${args[$i]}" == --output-last-message ]]; then
            printf '%s\n' "$reply" > "${args[$((i+1))]}"
            exit 0
        fi
    done
    exit 8
else
    printf '%s\n' "$reply"
fi
SH
chmod 700 "$base/bin/fake-harness"
ln -sf fake-harness "$base/bin/claude"
ln -sf fake-harness "$base/bin/codex"
ln -sf fake-harness "$base/bin/custom"

make_config() {
    local kind="$1" project="$2" config="$3" command="${4:-}"
    local -a args=(bash "$repo/tests/support/fixture.sh" config "$config"
        --backend "$kind" --project "$project")
    if [[ "$kind" == command ]]; then args+=(--command "$command"); fi
    "${args[@]}"
}

call_tool() {
    local config="$1" name="$2" args="$3"
    local capture="$base/rpc-$(uuidgen)" result=0
    jq -cn --arg name "$name" --argjson args "$args" '{jsonrpc:"2.0",id:1,method:"tools/call",params:{name:$name,arguments:$args}}' > "$capture.request"
    MIMIR_CONFIG="$config" "$mcp" < "$capture.request" > "$capture.stdout" 2> "$capture.stderr" || result=$?
    printf '%s\n' "$result" > "$capture.exit"
    if [[ "$result" -ne 0 ]]; then
        cat "$capture.stderr" >&2
        return "$result"
    fi
    jq -er '.result.content[0].text | fromjson' "$capture.stdout"
}

current_config=
current_project=
server_pid=
stop_server() {
    if [[ -n "$server_pid" ]]; then
        kill -TERM "$server_pid" 2>/dev/null || true
        wait "$server_pid"
        server_pid=
    fi
}
cleanup_current() {
    stop_server || true
    if [[ -n "$current_project" ]]; then
        call_tool "$current_config" delete_project "$(jq -nc --arg project "$current_project" '{project:$project}')" >/dev/null || true
    fi
}
trap cleanup_current EXIT

seed() {
    local config="$1" project="$2"
    local args
    args="$(jq -cn --arg case "$(uuidgen)" --arg project "$project" '{expected_revision:0,experience:{project:$project,problem:"adapter fixture",conditions:[$case],decision:"inspect result",reasoning:"detect empty runs",expectation:"one result",observation:"one result",outcome:"success",lesson:"verify the result",applicability:"adapter check",evidence:[{type:"verification",property:"result count",method:"inspect output",expected:"1",actual:"1"}]}}')"
    call_tool "$config" record_experience "$args" | jq -er 'select(.revision == 1) | .experience.id'
}

start_server() {
    local label="$1" config="$2"
    PATH="$base/bin:$PATH" "$bin" judge watch --config "$config" --state-dir "$base/state-$label" \
        > "$base/$label-serve.stdout" 2> "$base/$label-serve.stderr" &
    server_pid=$!
}

wait_for_report() {
    local label="$1" condition="$2"
    for ((i=0; i<1200; i++)); do
        if [[ -e "$base/state-$label/judge-status.json" ]] &&
            jq -e "$condition" "$base/state-$label/judge-status.json" >/dev/null; then
            return 0
        fi
        kill -0 "$server_pid" 2>/dev/null || break
        sleep 0.05
    done
    cat "$base/$label-serve.stderr" >&2
    return 1
}

for kind in claude-code codex command; do
    project="step6-${kind}-$(uuidgen)"
    config="$base/${kind}.toml"
    current_config="$config"
    current_project="$project"
    make_config "$kind" "$project" "$config" "$base/bin/custom"
    id="$(seed "$config" "$project")"
    start_server "$kind" "$config"
    args=$(jq -nc --arg id "$id" '{id:$id}')
    for ((i=0; i<1200; i++)); do
        history=$(call_tool "$config" get_learning_review "$args")
        if jq -e '.reviewed_revision == .revision and .review_revision == 1 and .review.decision == "accept" and .review.candidates[0].approach == "verify the result"' <<< "$history" >/dev/null; then
            break
        fi
        kill -0 "$server_pid"
        sleep 0.05
    done
    ((i < 1200))
    stop_server
    call_tool "$config" delete_project "$(jq -nc --arg project "$project" '{project:$project}')" >/dev/null
    current_project=
done

project="discard-$(uuidgen)"
config="$base/discard.toml"
current_config="$config"
current_project="$project"
make_config command "$project" "$config" "$base/bin/custom"
id=$(seed "$config" "$project")
export MIMIR_JUDGE_FIXTURE_MODE=discard
start_server discard "$config"
wait_for_report discard '.status == "complete" and .confirmed == 1 and .unavailable == 0'
stop_server
unset MIMIR_JUDGE_FIXTURE_MODE
call_tool "$config" pending_experiences "$(jq -nc --arg project "$project" '{project:$project}')" | jq -e 'length == 0'
current_project=

for mode in crash malformed oversized slow fork 'done'; do
    project="step6-${mode}-$(uuidgen)"
    config="$base/${mode}.toml"
    current_config="$config"
    current_project="$project"
    make_config command "$project" "$config" "$base/judge-process-fixture"
    seed "$config" "$project" >/dev/null
    export MIMIR_JUDGE_FIXTURE_MODE="$mode"
    export MIMIR_JUDGE_FIXTURE_PID_FILE="$base/descendant.pid"
    if [[ "$mode" == slow || "$mode" == fork ]]; then
        # The test driver cancels deliberately stalled fixtures. Mimir itself
        # does not impose model/tool-call budgets or review timeouts.
        export MIMIR_JUDGE_FIXTURE_READY_FILE="$base/${mode}.ready"
        bash "$repo/tests/support/fixture.sh" cancel --ready "$MIMIR_JUDGE_FIXTURE_READY_FILE" \
            --report "$base/${mode}-report.json" -- "$bin" judge watch --config "$config" \
            --state-dir "$base/state-${mode}"
        unset MIMIR_JUDGE_FIXTURE_READY_FILE
        test ! -s "$base/${mode}-report.json"
    else
        start_server "$mode" "$config"
        wait_for_report "$mode" '.status == "blocked" and .confirmed == 0'
        stop_server
    fi
    if [[ "$mode" == fork ]]; then
        pid="$(cat "$base/descendant.pid")"
        for _ in $(seq 1 30); do
            if [[ ! -e "/proc/$pid/stat" ]] || [[ "$(awk '{print $3}' "/proc/$pid/stat")" == Z ]]; then break; fi
            sleep 0.05
        done
        test ! -e "/proc/$pid/stat" || test "$(awk '{print $3}' "/proc/$pid/stat")" == Z
    fi
    unset MIMIR_JUDGE_FIXTURE_MODE MIMIR_JUDGE_FIXTURE_PID_FILE
    call_tool "$config" delete_project "$(jq -nc --arg project "$project" '{project:$project}')" >/dev/null
    current_project=
done

project="step6-incompatible-$(uuidgen)"
config="$base/incompatible.toml"
current_config="$config"
current_project="$project"
make_config claude-code "$project" "$config"
seed "$config" "$project" >/dev/null
rm -f "$base/incompatible-invoked-model"
export MIMIR_JUDGE_FIXTURE_MODE=incompatible
start_server incompatible "$config"
wait_for_report incompatible '.status == "blocked" and .confirmed == 0'
stop_server
unset MIMIR_JUDGE_FIXTURE_MODE
test ! -e "$base/incompatible-invoked-model"
call_tool "$config" delete_project "$(jq -nc --arg project "$project" '{project:$project}')" >/dev/null
current_project=

project="step6-watch-$(uuidgen)"
config="$base/watch.toml"
current_config="$config"
current_project="$project"
make_config command "$project" "$config" "$base/bin/custom"
broken=$(seed "$config" "$project")
healthy=$(seed "$config" "$project")
printf '%s\n' "$broken" > "$base/failing-source"
bash "$repo/tests/support/fixture.sh" cancel \
    --ready "$base/state-watch/judge-status.json" --held-review "$broken" \
    --report "$base/watch-stdout" -- "$bin" judge watch --config "$config" \
    --state-dir "$base/state-watch"
test ! -s "$base/watch-stdout"
printf '%s\n' "$broken" "$healthy" "$broken" > "$base/expected-order"
diff -u "$base/expected-order" "$base/attempt-order"
call_tool "$config" get_experience "$(jq -nc --arg id "$healthy" '{id:$id}')" | jq -e '.reviewed_revision == 1' >/dev/null
call_tool "$config" pending_experiences "$(jq -nc --arg project "$project" '{project:$project}')" | jq -e --arg id "$broken" 'length == 1 and .[0].experience.id == $id' >/dev/null
diagnostic=$("$bin" judge diagnostics --list --json --config "$config" --state-dir "$base/state-watch" |
    jq -er --arg id "$broken" '[.attempts[] | select(.experience_id == $id)] | select(length == 2) | first.id')
"$bin" judge diagnostics --json --id "$diagnostic" --config "$config" --state-dir "$base/state-watch" \
    | jq -e '.trace.transcript.events | any(.kind == "model_error")' >/dev/null
# The operator restores the backend, opens the emailed command and chooses verification.
rm "$base/failing-source"
start_server watch "$config"
for ((i=0; i<1200; i++)); do
    if jq -e --argjson pid "$server_pid" '.pid == $pid' "$base/state-watch/judge-runtime.json" >/dev/null; then break; fi
    kill -0 "$server_pid"
    sleep 0.05
done
((i < 1200))
printf 'v\na\n' | "$bin" judge repair --config "$config" --state-dir "$base/state-watch" --experience "$broken" --revision 1 > "$base/operator-repair"
stop_server
call_tool "$config" get_experience "$(jq -nc --arg id "$broken" '{id:$id}')" | jq -e '.reviewed_revision == 1' >/dev/null
call_tool "$config" delete_project "$(jq -nc --arg project "$project" '{project:$project}')" >/dev/null
current_project=
printf 'judge adapter fixtures passed: Claude, Codex, custom, crash, malformed, oversized, cancellation, descendant cleanup, false completion, incompatible flags, quiet watch retry\n'
