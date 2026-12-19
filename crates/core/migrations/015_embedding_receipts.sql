-- #!migration
-- name: "embedding-receipts",
-- description: "Bind a belief vector to its encoder, source text and output.",
-- requires: "belief-embeddings";
ALTER TABLE public.belief_embeddings ADD COLUMN encoder_revision text;
ALTER TABLE public.belief_embeddings ADD COLUMN input_digest text;
ALTER TABLE public.belief_embeddings ADD COLUMN output_digest text;
