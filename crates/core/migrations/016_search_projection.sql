-- #!migration
-- name: "search-projection",
-- description: "Maintain snapshot-consistent search rows, review contributions and vector validation.",
-- requires: ["embedding-receipts", "learning-ledger"];

-- Keep one contribution per review version. Only the active pointer decides
-- visibility, so correcting one of two reviews cannot revive the same ID.
CREATE TABLE public.mimir_retirements (
    experience_id uuid NOT NULL,
    revision bigint NOT NULL,
    source_revision bigint NOT NULL,
    belief_id uuid NOT NULL,
    PRIMARY KEY (experience_id, revision, belief_id),
    FOREIGN KEY (experience_id, revision)
      REFERENCES public.mimir_review_versions(experience_id, revision)
      ON DELETE CASCADE ON UPDATE CASCADE
);
INSERT INTO public.mimir_retirements
SELECT DISTINCT r.experience_id,r.revision,r.experience_revision,v::uuid
FROM public.mimir_review_versions r
CROSS JOIN LATERAL jsonb_array_elements_text(r.payload->'superseded_beliefs') v;

CREATE FUNCTION public.mimir_capture_retirements() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
    IF TG_OP = 'UPDATE' THEN
        DELETE FROM public.mimir_retirements
        WHERE experience_id=NEW.experience_id AND revision=NEW.revision;
    END IF;
    INSERT INTO public.mimir_retirements
    SELECT DISTINCT NEW.experience_id,NEW.revision,NEW.experience_revision,v::uuid
    FROM jsonb_array_elements_text(NEW.payload->'superseded_beliefs') v;
    RETURN NEW;
END
$$;
CREATE TRIGGER mimir_retirement_changed AFTER INSERT OR UPDATE ON public.mimir_review_versions
FOR EACH ROW EXECUTE FUNCTION public.mimir_capture_retirements();

-- Keep ordinary 768-component rows inline. Larger provider vectors
-- remain eligible for out-of-line storage.
ALTER TABLE public.belief_embeddings SET (toast_tuple_target=8000);
-- Recompute on every replacement, including writes from older clients.
ALTER TABLE public.belief_embeddings ADD COLUMN verified_dims integer
    GENERATED ALWAYS AS (CASE WHEN vector_norm(embedding)>0 AND
      output_digest=encode(sha256(vector_send(embedding)),'hex')
      THEN vector_dims(embedding) END) STORED;

CREATE TABLE public.mimir_search (
    vertex ag_catalog.graphid PRIMARY KEY,
    version xid NOT NULL,
    location tid NOT NULL,
    belief_id uuid NOT NULL,
    content text NOT NULL,
    digest text NOT NULL,
    project text,
    memory_type text,
    alpha float8, beta float8,
    properties jsonb NOT NULL
);
CREATE INDEX mimir_search_order ON public.mimir_search(location);
CREATE INDEX mimir_search_owner ON public.mimir_search(belief_id);
CREATE INDEX mimir_search_project ON public.mimir_search(project);

-- Cypher writes bypass ordinary row triggers. Compare physical versions
-- in the same snapshot and decode only new or changed properties.
DO $migration$
BEGIN
    IF to_regclass(format('%I."Belief"',current_database())) IS NULL THEN
        EXECUTE format('SELECT ag_catalog.create_vlabel(%L,''Belief'')',current_database());
    END IF;
    EXECUTE format('CREATE VIEW public.mimir_vertices AS SELECT id AS vertex,
        xmin AS version, ctid AS location, properties FROM %I."Belief"',current_database());
END
$migration$;

CREATE VIEW public.mimir_changed AS
SELECT v.* FROM public.mimir_vertices v LEFT JOIN public.mimir_search s
ON s.vertex=v.vertex AND s.version=v.version AND s.location=v.location
WHERE s.vertex IS NULL;

CREATE FUNCTION public.mimir_sync_search() RETURNS void LANGUAGE plpgsql AS $$
BEGIN
    DELETE FROM public.mimir_search s WHERE NOT EXISTS
        (SELECT FROM public.mimir_vertices v WHERE v.vertex=s.vertex);
    WITH changed AS MATERIALIZED (
        SELECT vertex,version,location,properties::text::jsonb AS p FROM public.mimir_changed
    )
    INSERT INTO public.mimir_search
    SELECT vertex,version,location,(p->>'id')::uuid,p->>'content',
        encode(sha256(convert_to(p->>'content','UTF8')),'hex'),
        p->>'project',p->>'memory_type',(p->>'alpha')::float8,(p->>'beta')::float8,p FROM changed
    ON CONFLICT (vertex) DO UPDATE SET version=excluded.version,
        location=excluded.location, belief_id=excluded.belief_id, content=excluded.content,
        digest=excluded.digest, project=excluded.project, memory_type=excluded.memory_type,
        alpha=excluded.alpha,beta=excluded.beta,properties=excluded.properties;
END
$$;
SELECT public.mimir_sync_search();
