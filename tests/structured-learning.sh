#!/usr/bin/env bash
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"
bash "$repo/tests/support/fixture.sh" check
call(){
 jq -cn --arg tool "$1" --argjson args "$2" '{jsonrpc:"2.0",id:1,method:"tools/call",params:{name:$tool,arguments:$args}}' | "$MIMIR_TEST_MCP" | jq -c 'if .error or .result.isError then error(tostring) else .result.content[0].text|fromjson end'
}
call learning_capabilities '{}' | jq -e '.contract_version==5'
if (($#==0));then set -- "$repo/docs/claude-code-setup/skill/SKILL.md";fi
for file in "$@";do
 req=$(awk '/^```json$/{f=1;next} f&&/^```/{exit} f' "$file")
 project=$(jq -cr '{project:.experience.project}' <<<"$req")
 for mutation in '.experience.outcome="unknown"' '.experience.evidence=[]' '.experience.reasoning=" "' '.experience.evidence=["success"]' 'del(.experience.applicability)'; do
   call record_experience "$(jq -c "$mutation" <<<"$req")" | jq -e '.status=="needs_correction"'
 done
 call pending_experiences "$project"|jq -e 'length==0'
 saved=$(call record_experience "$req")
 id=$(jq -er 'select(.revision==1)|.experience.id' <<<"$saved")
 key=$(jq -cn --arg id "$id" '{id:$id}')
 call record_experience "$req"|jq -e --arg id "$id" '.experience.id==$id'
 call pending_experiences "$project"|jq -e 'length==1'
 review=$(jq -cn --arg id "$id" '{expected_review_revision:0,review:{experience_id:$id,experience_revision:1,reviewer:"independent",rationale:"Measured zero matched tests",decision:"accept",evidence_index:0,candidates:[{kind:"pattern",key:"check",situation:"exact name filter",approach:"check executed count"}]}}')
 if call review_experience "$review" | jq -e '.reviewed_revision==1';then exit 1;fi
 judge(){ MIMIR_JUDGE_SESSION=1 call review_experience "$1"; }
 if judge "$(jq '.review.evidence_index=1' <<<"$review")" | jq -e '.reviewed_revision==1';then exit 1;fi
 call get_experience "$key"|jq -e '.reviewed_revision==0'
 accepted=$(judge "$review")
 pattern=$(jq -er 'select(.reviewed_revision==1)|.candidate_ids.check' <<<"$accepted")
 judge "$review"|jq -e --arg p "$pattern" '.candidate_ids.check==$p'
 context=$(jq -c '.context="exact name filter"' <<<"$project")
 counts(){ call query_learning_context "$context" | jq -ce --arg p "$pattern" '.patterns[]|select(.pattern.id==$p)|[.successes,.failures]'; }
 [[ $(counts) == '[0,0]' ]]
 correction=$(jq -c --arg id "$id" --arg p "$pattern" '.expected_revision=1|.experience.id=$id|.experience.pattern_id=$p|.experience.observation="Still no matches"' <<<"$req")
 call record_experience "$correction"|jq -e '.revision==2'
 [[ $(counts) == '[0,0]' ]]
 reject=$(jq -c '.expected_review_revision=1|.review.experience_revision=2|.review.decision="reject"|del(.review.candidates,.review.evidence_index)' <<<"$review")
 judge "$reject"|jq -e '.discarded'
 call get_experience "$key"|jq -e '.revision==1 and .reviewed_revision==1'
 call get_learning_review "$key"|jq -e '.review.decision=="accept"'
 call record_experience "$correction"|jq -e '.revision==3'
 call record_experience "$correction"|jq -e '.revision==3'
 if judge "$reject"|jq -e '.discarded';then exit 1;fi
 # A linked correction must retain the observation without redeclaring the procedure.
 linked=$(jq -c '.expected_review_revision=1|.review.experience_revision=3' <<<"$review")
 if judge "$linked" | jq -e '.reviewed_revision==3';then exit 1;fi
 [[ $(counts) == '[0,0]' ]]
 reinforce=$(jq -c '.review.decision="reinforce"|del(.review.candidates)' <<<"$linked")
 judge "$reinforce" | jq -e '.reviewed_revision==3'
 judge "$reinforce" | jq -e '.reviewed_revision==3 and .review_revision==2'
 call get_learning_review "$key" | jq -e '.review.decision=="reinforce" and .review.evidence_index==0'
 [[ $(counts) == '[0,1]' ]]
 for decision in reject duplicate;do
   new=$(call record_experience "$(jq -c '.experience.observation="A second run selected no tests"' <<<"$req")"|jq -er '.experience.id')
   judge "$(jq -c --arg id "$new" --arg d "$decision" '.expected_review_revision=0|.review.experience_revision=1|.review.experience_id=$id|.review.decision=$d' <<<"$reject")"|jq -e '.discarded'
   call get_experience "$(jq -cn --arg id "$new" '{id:$id}')"|jq -e '.==null'
 done
 call pending_experiences "$project"|jq -e 'length==0'
 call delete_project "$project"
 echo "verified $file"
done
