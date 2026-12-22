-- #!migration
-- name: "evidence-only",
-- description: "Keep evidence text and item identities, retire source fields and omit empty reviews.",
-- requires: ["search-projection", "learning-assessments", "postgres-item-allocation"];

-- Convert both the submitted and resolved representations in the same transaction.
CREATE FUNCTION public.mimir_plain_items(items jsonb) RETURNS jsonb
LANGUAGE sql IMMUTABLE AS $$
    SELECT COALESCE(jsonb_agg(item - 'source_ref' ORDER BY n), '[]')
    FROM jsonb_array_elements(items) WITH ORDINALITY AS a(item,n)
$$;

ALTER TABLE public.mimir_learning_item_owners ADD COLUMN statement text;
WITH historical AS (
    SELECT experience_id, revision, jsonb_array_elements(payload->'learning_items') item
    FROM public.mimir_experience_versions
    UNION ALL
    SELECT experience_id, revision, jsonb_array_elements(payload->'extracted_items')
    FROM public.mimir_review_versions
), owners AS (
    SELECT DISTINCT ON (experience_id, item->>'id') experience_id, item
    FROM historical ORDER BY experience_id, item->>'id', revision DESC, item->>'statement'
)
UPDATE public.mimir_learning_item_owners o SET statement = h.item->>'statement'
FROM owners h WHERE h.experience_id=o.experience_id AND h.item->>'id'=o.item_id::text;
-- A reserved ID without a surviving item remains reserved and cannot be reassigned.
ALTER TABLE public.mimir_learning_item_owners DROP COLUMN source_ref;

UPDATE public.mimir_experience_versions SET payload =
    (payload - 'source' - 'source_records') ||
    CASE WHEN jsonb_array_length(payload->'source_records') > 0 THEN
        jsonb_build_object('evidence', (SELECT jsonb_agg(x->'text' ORDER BY n)
            FROM jsonb_array_elements(payload->'source_records') WITH ORDINALITY AS a(x,n)))
    ELSE '{}'::jsonb END ||
    CASE WHEN payload ? 'learning_items' THEN
        jsonb_build_object('learning_items',public.mimir_plain_items(payload->'learning_items'))
    ELSE '{}'::jsonb END;

CREATE FUNCTION public.mimir_plain_review(doc jsonb, pending jsonb) RETURNS jsonb
LANGUAGE sql IMMUTABLE STRICT AS $$
    SELECT (doc - 'source_coverage') ||
        CASE WHEN doc ? 'extracted_items' THEN
            jsonb_build_object('extracted_items',public.mimir_plain_items(doc->'extracted_items'))
        ELSE '{}'::jsonb END ||
        CASE WHEN pending <> '[]' THEN jsonb_build_object('unresolved_items',pending)
        ELSE '{}'::jsonb END
$$;

WITH accounting AS (
    SELECT r.experience_id,r.revision,COALESCE((
        SELECT jsonb_agg(n-1 ORDER BY n)
        FROM jsonb_array_elements(COALESCE(v.payload->'learning_items','[]') ||
            COALESCE(r.payload->'extracted_items','[]')) WITH ORDINALITY AS a(item,n)
        WHERE NOT EXISTS (SELECT FROM jsonb_array_elements(r.payload->'assessments') assessment
            WHERE assessment->'item_ids' ? (item->>'id'))
    ),'[]') pending
    FROM public.mimir_review_versions r JOIN public.mimir_experience_versions v
    ON v.experience_id=r.experience_id AND v.revision=r.experience_revision
)
UPDATE public.mimir_review_versions r SET payload=public.mimir_plain_review(r.payload,a.pending),
    request=public.mimir_plain_review(r.request,a.pending)
FROM accounting a WHERE r.experience_id=a.experience_id AND r.revision=a.revision;
DROP FUNCTION public.mimir_plain_review(jsonb,jsonb);
DROP FUNCTION public.mimir_plain_items(jsonb);

ALTER TABLE public.mimir_experiences ADD COLUMN unresolved_items jsonb;
UPDATE public.mimir_experiences e SET unresolved_items=COALESCE(r.payload->'unresolved_items','[]')
FROM public.mimir_review_versions r WHERE e.id=r.experience_id AND e.review_revision=r.revision
  AND e.revision=r.experience_revision AND NOT (payload @? '$.candidates[0]' OR payload @? '$.assessments[0]'
    OR payload @? '$.extracted_items[0]' OR payload @? '$.superseded_beliefs[0]'
    OR payload @? '$.feedback[0]' OR payload @? '$.candidate_feedback[0]'
    OR payload @? '$.links[0]' OR payload @? '$.candidate_links[0]');
DELETE FROM public.mimir_review_versions WHERE NOT (payload @? '$.candidates[0]' OR payload @? '$.assessments[0]'
    OR payload @? '$.extracted_items[0]' OR payload @? '$.superseded_beliefs[0]'
    OR payload @? '$.feedback[0]' OR payload @? '$.candidate_feedback[0]'
    OR payload @? '$.links[0]' OR payload @? '$.candidate_links[0]');
ALTER TABLE public.mimir_review_versions ADD CONSTRAINT mimir_requires_learning
CHECK (payload @? '$.candidates[0]' OR payload @? '$.assessments[0]'
    OR payload @? '$.extracted_items[0]' OR payload @? '$.superseded_beliefs[0]'
    OR payload @? '$.feedback[0]' OR payload @? '$.candidate_feedback[0]'
    OR payload @? '$.links[0]' OR payload @? '$.candidate_links[0]');
