-- #!migration
-- name: "structured-learning",
-- description: "Separate proposed revisions from accepted evidence and prevent duplicate submissions.",
-- requires: "evidence-only";

ALTER TABLE public.mimir_experiences
  ADD COLUMN queued_revision bigint,
  ADD COLUMN last_submission bigint,
  ADD CONSTRAINT valid_queue CHECK (queued_revision IS NULL OR
    (queued_revision >= revision AND queued_revision = last_submission));
CREATE UNIQUE INDEX mimir_proposal_identity ON public.mimir_experience_versions
  (md5((payload->'proposal')::text))
  WHERE payload ? 'proposal';
