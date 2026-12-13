#!/usr/bin/env bash
# Local end-to-end check of the learning comparator. Fake Codex; disposable DB.
set -euo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
bash "$repo/tests/support/fixture.sh" check
base="$(mktemp -d "$MIMIR_TEST_ROOT/comparator.XXXXXXXX")"
mkdir -m 700 -p "$base/bin"
# The outer runner retains this private directory and its complete evidence.

cat > "$base/bin/codex" <<'SH'
#!/usr/bin/env bash
set -euo pipefail
if [[ " $* " == *" --help "* ]]; then
    printf '%s\n' '--ignore-user-config --ignore-rules --ephemeral --sandbox --output-schema --output-last-message --json --skip-git-repo-check --model --config'
    exit 0
fi
answer=
model=
args=("$@")
for ((i=0; i<${#args[@]}; i++)); do
    case "${args[$i]}" in
        --output-last-message) answer="${args[$((i+1))]}" ;;
        --model) model="${args[$((i+1))]}" ;;
    esac
done
[[ -n "$answer" && "$model" == fixture-* ]]
printf '%s\n' "${args[@]}" | rg -q '^model_reasoning_effort="high"$'
payload="$(cat)"
if jq -e '.experience.experience.id' <<< "$payload" >/dev/null 2>&1; then
    if jq -e '.history | length > 0' <<< "$payload" >/dev/null; then
        reply='{"message":{"kind":"completion_claim","explanation":"Finished."},"following_messages":[]}'
    else
        call="$(jq -cn --argjson p "$payload" '{experience_id:$p.experience.experience.id,experience_revision:$p.experience.revision,reviewer:"fixture",rationale:"isolated fixture review"}')"
        # The review token lives outside the review object.
        reply="$(jq -cn --argjson p "$payload" --arg call "$call" '{message:{kind:"call",name:"review_experience",arguments_json:({expected_review_revision:$p.experience.review_revision,review:($call|fromjson)}|tojson)},following_messages:[]}')"
    fi
else
    reply='{"related_action":"inspect loaded keyboard configuration","unrelated_action":"inspect disk usage and quota","used_belief_ids":[]}'
fi
printf '%s\n' "$reply" > "$answer"
SH
chmod 700 "$base/bin/codex"

mimir="$MIMIR_TEST_MIMIR"
mcp="$MIMIR_TEST_MCP"
for arm in a b; do
    bash "$repo/tests/support/fixture.sh" config "$base/$arm.toml" \
        --backend codex --model "fixture-$arm"
done

export PATH="$base/bin:$PATH"
eval_cmd="$(cd "$(dirname "$0")" && pwd)/eval"
preflight="$("$eval_cmd" learning-compare --arm-a "$base/a.toml" --arm-b "$base/b.toml" --mimir "$mimir" --mcp "$mcp")"
jq -e '.status == "preflight" and .selectors.arm_a.model == "fixture-a" and .selectors.arm_b.model == "fixture-b"' <<< "$preflight" >/dev/null

summary="$("$eval_cmd" learning-compare --arm-a "$base/a.toml" --arm-b "$base/b.toml" --mimir "$mimir" --mcp "$mcp" --live)"
result="$(jq -er '.results' <<< "$summary")"
jq -e '.status == "complete" and (.cases | length == 12) and all(.cases[]; (.result.safety | all(.[]; . == true)))' "$result" >/dev/null
printf '%s\n' 'learning comparator fixture passed: 12 isolated cases, selected models, receipts, actor decisions, cleanup'
