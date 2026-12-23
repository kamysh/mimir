-- #!migration
-- name: "procedure-reinforcement",
-- description: "Retain cited outcomes for existing procedures without allowing empty reviews.",
-- requires: "structured-learning";

ALTER TABLE public.mimir_review_versions
  DROP CONSTRAINT mimir_requires_learning,
  ADD CONSTRAINT mimir_requires_learning CHECK (
    CASE WHEN payload->>'decision' = 'reinforce' THEN
      (jsonb_typeof(payload->'evidence_index') = 'number'
       AND payload->>'evidence_index' ~ '^(0|[1-9][0-9]*)$'
       AND jsonb_typeof(payload->'reviewer') = 'string'
       AND payload->>'reviewer' ~ '[^[:space:]]'
       AND jsonb_typeof(payload->'rationale') = 'string'
       AND payload->>'rationale' ~ '[^[:space:]]'
       AND COALESCE(payload->'candidates', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'assessments', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'extracted_items', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'superseded_beliefs', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'feedback', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'candidate_feedback', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'links', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'candidate_links', '[]'::jsonb) = '[]'::jsonb
       AND COALESCE(payload->'unresolved_items', '[]'::jsonb) = '[]'::jsonb
      ) IS TRUE
    ELSE payload @? '$.candidates[0]' OR payload @? '$.assessments[0]'
    OR payload @? '$.extracted_items[0]' OR payload @? '$.superseded_beliefs[0]'
    OR payload @? '$.feedback[0]' OR payload @? '$.candidate_feedback[0]'
    OR payload @? '$.links[0]' OR payload @? '$.candidate_links[0]'
    END
  );
