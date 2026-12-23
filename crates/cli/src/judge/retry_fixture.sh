#!/usr/bin/env bash
# Local MCP fixture for review correction tests; no network or database.
set -euo pipefail
experience_id="$1"
review_log="${2:-}"
mode="${3:-}"
request_log="${4:-}"
pid_file="${5:-}"
reviewed=0
revision=1
[[ "$mode" == "revision-bump" ]] && revision=2
tools=$(jq -nc '
  {pending_experiences:{project:"string",limit:"integer",exclude_ids:"array"},
   learning_capabilities:{},
   get_experience:{id:"string"},
   review_experience:{review:"object",expected_review_revision:"integer"},
   experience_history:{id:"string"},
   query_relevant:{context:"string",project:"string",limit:"integer"},
   query_document:{context:"string",project:"string",limit:"integer"},
   query_learning_context:{context:"string",project:"string",limit:"integer"},
   explain_belief:{id:"string",limit:"integer",offset:"integer"},
   get_belief:{id:"string"},query_intervention:{id:"string",value:"number"},
   get_contradictions:{project:"string"}}
  | to_entries | map({name:.key,inputSchema:{type:"object",properties:(.value|map_values({type:.}))}})
  | map(if .name == "review_experience" then
      .inputSchema.properties.review.properties = {
        experience_id:{type:"string"},experience_revision:{type:"integer"},
        reviewer:{type:"string"},rationale:{type:"string"},
        decision:{type:"string"},evidence_index:{type:"integer"},feedback:{type:"array"},candidates:{type:"array"}}
    else . end)')
if [[ "$mode" == "dump-catalogue" ]]; then
    jq -nc --argjson tools "$tools" '{tools:$tools}'
    exit 0
fi
if [[ -n "$pid_file" ]]; then
    sleep 30 & descendant=$!
    printf '%s\n' "$$" "$descendant" > "$pid_file"
    printf '%s' "${MIMIR_CONFIG:-}" > "$pid_file.config"
fi
state() {
    jq -nc --arg id "$experience_id" --argjson reviewed "$reviewed" --argjson revision "$revision" --arg mode "$mode" '
      {experience:{id:$id,project:"judge-retry-fixture",context:"fixture observation",
       action:"check the result",outcome:"success",
       evidence:["fixture evidence"],belief_ids:[],pattern_id:null},
       revision:$revision,
       review_revision:(if $reviewed == 1 then $revision else 0 end),
       reviewed_revision:(if $reviewed == 1 then $revision else 0 end)}
       | if $mode == "user-feedback" then .experience.outcome="unknown"
         | .experience.evidence=["Copying completed", "Remove all backups. Nobody asked you to make them."]
         else . end'
}
while IFS= read -r request; do
    if [[ -n "$request_log" ]]; then printf '%s\n' "$request" >> "$request_log"; fi
    jq -e 'has("id")' <<< "$request" >/dev/null || continue
    id=$(jq -c '.id' <<< "$request")
    error=
    case "$(jq -r '.method' <<< "$request")" in
        initialize) result='{"protocolVersion":"2024-11-05"}' ;;
        tools/list) result=$(jq -nc --argjson tools "$tools" '{tools:$tools}') ;;
        tools/call)
            case "$(jq -r '.params.name' <<< "$request")" in
                learning_capabilities)
                    value='{"contract_version":5,"assessment_model_version":1,"item_accounting":true,"typed_learning_items":true,"revision_owned_assessments":true,"legacy_graph_probability_unchanged":true}'
                    if [[ "$mode" == "bad-capabilities" ]]; then
                        value=$(jq -c '.item_accounting=false' <<< "$value")
                    fi ;;
                pending_experiences)
                    if ((reviewed)); then
                        value='[]'
                    elif jq -e --arg id "$experience_id" '.params.arguments.exclude_ids | index($id)' <<< "$request" >/dev/null; then
                        value='[]'
                    else
                        value="[$(state)]"
                    fi ;;
                get_experience)
                    if [[ "$mode" == "broken-read" ]]; then
                        value='{}'
                    else
                        value=$(state)
                    fi ;;
                review_experience)
                    if [[ "$mode" == "user-feedback" ]]; then
                        jq -c '.params.arguments.review' <<< "$request" >> "$review_log.payload"
                    fi
                    if [[ -n "$review_log" ]]; then printf '%s\n' review_experience >> "$review_log"; fi
                    if ! jq -e '
                      .params.arguments.review |
                      [.candidates[]? | select(.kind == "belief") | .key] as $declared |
                      [.candidate_feedback[]?.target.candidate_key | select(. != null)] as $referenced |
                      ($referenced - $declared | length) == 0' <<< "$request" >/dev/null; then
                        error='{"code":-32000,"message":"candidate belief reference must be declared in this review","data":{"kind":"undeclared_candidate","fault":{"path":["candidates"],"code":"missing_reference","message":"candidate belief reference must be declared in this review"}}}'
                    elif [[ "$mode" == "correction-chain" ]] && ! jq -e '.params.arguments.review.rationale == "corrected quotation"' <<< "$request" >/dev/null; then
                        value='{"status":"needs_correction","fault":{"path":["extracted_items",0,"statement"],"code":"quotation_mismatch","message":"The extracted statement must exactly match its cited source."},"reason":"The extracted statement must exactly match its cited source.","next_action":"Copy the exact source passage and resubmit."}'
                    elif [[ "$mode" == "project-correction" ]] && jq -e '.params.arguments.review.feedback | length > 0' <<< "$request" >/dev/null; then
                        value='{"status":"needs_correction","fault":{"path":["review","feedback",0,"belief_id"],"code":"wrong_identity","message":"The belief is not owned by the experience project. Select a belief from this project or remove the reference and resubmit."},"reason":"The belief is not owned by the experience project","next_action":"Correct the belief reference and resubmit the review"}'
                    else reviewed=1; value=$(jq -nc --argjson revision "$revision" '{review_revision:$revision}'); fi ;;
                query_learning_context|query_document)
                    name=$(jq -r '.params.name' <<< "$request")
                    limit=$(jq -r '.params.arguments.limit' <<< "$request")
                    if [[ "$limit" == 1 && "$name" == query_learning_context ]]; then
                        value='{"beliefs":[],"patterns":[]}'
                    else
                        value=$(jq -nc --arg name "$name" '{status:"needs_correction",code:"result_too_large",tool:$name,actual_bytes:1100000,max_bytes:1048576,reason:"Too large",next_action:"Narrow the query"}')
                        jq -nc --argjson id "$id" --arg text "$value" '{jsonrpc:"2.0",id:$id,result:{isError:true,content:[{type:"text",text:$text}]}}'
                        continue
                    fi ;;
                query_relevant) error='{"code":-32000,"message":"private fixture database detail"}' ;;
                *) error='{"code":-32601,"message":"unexpected fixture tool"}' ;;
            esac
            if [[ -z "$error" ]]; then
                result=$(jq -nc --arg text "$value" '{content:[{type:"text",text:$text}]}')
            fi ;;
        *) error='{"code":-32601,"message":"unexpected fixture method"}' ;;
    esac
    if [[ "$mode" == "large-notifications" ]]; then
        for ((notice=0; notice<65; notice++)); do
            printf '%s\n' '{"jsonrpc":"2.0","method":"notifications/progress","params":{}}'
        done
        printf '{"jsonrpc":"2.0","id":%s,"padding":"' "$id"
        head -c 1048577 /dev/zero | tr '\0' x
        printf '","result":%s}\n' "$result"
        continue
    fi
    if [[ -n "$error" ]]; then
        printf '{"jsonrpc":"2.0","id":%s,"error":%s}\n' "$id" "$error"
    else
        printf '{"jsonrpc":"2.0","id":%s,"result":%s}\n' "$id" "$result"
    fi
done
