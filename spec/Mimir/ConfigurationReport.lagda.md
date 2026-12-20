# What does this configuration actually do?

A successful offline check should explain the file that passed validation.
Read it once. Keep the supplied keys alongside the decoded values. For
example, an explicit four-worker limit and the default of four produce
identical schedules, but only the first survives a change to the default.
Reading the path a second time could describe a replacement file.

List each supported setting, including those inactive in the chosen mode.
The catalogue below gives the activation condition, fallback, disclosure
rule and meaning of each key. An absent judge disables review. A configured
judge with no worker setting uses four. An inactive email transport has no
effective retry interval. An active one uses 300 seconds unless overridden.
A local model overrides a supplied hosted model name. A blank cache path
selects the normal cache. Neither a runtime lookup nor a missing required
value is a known, usable default.

A dump of the input would expose passwords and omit defaults. A dump of the
decoded record would lose provenance and might print secrets in command
arguments or URLs. Only explicitly public fields can carry file text into
the report. Runtime lookups describe precedence without reading password
files, contacting providers, or starting subprocesses. Validation errors
keep their existing exit codes and produce no successful report.

```agda
{-# OPTIONS --safe #-}
module Mimir.ConfigurationReport where

open import Data.Bool using (Bool; true; false; not; _∧_)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe using (Maybe; just; nothing; is-just; is-nothing)
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

import Mimir.ConfigurationValues as C
import Mimir.JudgeConfiguration as J
import Mimir.NotificationConfig as N

data Applies : Set where
  always passfile tls embedding hosted local judging codexOnly apiOnly commandOnly mail authenticated passwordAuth oauth microsoft : Applies

data Fallback : Set where
  mandatory lookupPassword lookupFile preferTls systemRoots unset disabled modelChoice emptyKey wholeInput modelCache noSweep workerLimit allPending allProjects mcpProgram noArgs cliEffort providerUrl mailSwitch noRecipients noDaily mailTimeout mailRetry mailAttempts : Fallback

data Disclosure : Set where showValue hideValue : Disclosure

record Setting : Set where
  constructor setting
  field key : String
        applies : Applies
        fallback : Fallback
        disclosure : Disclosure
        meaning : String

catalogue : List Setting
catalogue =
  setting "config_version" always mandatory showValue "Configuration format understood by this binary." ∷
  setting "logging.directory" always mandatory showValue "Directory for append-only operational logs." ∷
  setting "database.host" always mandatory showValue "PostgreSQL server address or Unix socket directory." ∷
  setting "database.port" always mandatory showValue "PostgreSQL connection port." ∷
  setting "database.dbname" always mandatory showValue "Database containing the belief graph." ∷
  setting "database.user" always mandatory showValue "PostgreSQL login role." ∷
  setting "database.password" always lookupPassword hideValue "Literal password takes precedence over PGPASSWORD and password files." ∷
  setting "database.pgpassfile" passfile lookupFile hideValue "File searched for a matching database password." ∷
  setting "database.ssl_mode" always preferTls showValue "TLS policy. Prefer tries TLS and permits plaintext fallback. Verify-full checks server identity." ∷
  setting "database.ssl_root_cert" tls systemRoots hideValue "Extra trusted CA certificate for server verification." ∷
  setting "database.ssl_client_cert" tls unset hideValue "Client certificate for mutual TLS, paired with ssl_client_key." ∷
  setting "database.ssl_client_key" tls unset hideValue "Private key paired with ssl_client_cert." ∷
  setting "embeddings.backend" embedding disabled showValue "Where text is encoded. Hosted backends send text to the provider." ∷
  setting "embeddings.model" embedding modelChoice showValue "Model used to encode text. Local uses a fixed model." ∷
  setting "embeddings.api_key" hosted emptyKey hideValue "Credential for the hosted embedding service." ∷
  setting "embeddings.batch_size" local wholeInput showValue "Maximum number of input texts per local batch." ∷
  setting "embeddings.cache_dir" local modelCache showValue "Directory for downloaded local model files." ∷
  setting "retirement.grace_hours" always noSweep showValue "Hours after defeat before a sweep may delete a belief. Zero allows immediate eligibility." ∷
  setting "judge.workers" judging workerLimit showValue "Maximum simultaneous reviews. Use 1 for sequential processing." ∷
  setting "judge.batch_size" judging allPending showValue "How many pending reviews to select at a time." ∷
  setting "judge.project" judging allProjects showValue "Restrict review selection to one project." ∷
  setting "judge.mcp_command" judging mcpProgram showValue "Executable that serves tools to the judge." ∷
  setting "judge.mcp_args" judging noArgs hideValue "Arguments passed to the MCP executable." ∷
  setting "llm.backend" judging mandatory showValue "How the judge invokes its language model." ∷
  setting "llm.model" judging mandatory showValue "Model requested for reviews." ∷
  setting "llm.reasoning_effort" codexOnly cliEffort showValue "Reasoning effort requested from Codex." ∷
  setting "llm.provider" apiOnly mandatory showValue "API provider and request protocol." ∷
  setting "llm.api_key" apiOnly mandatory hideValue "Credential for the review API." ∷
  setting "llm.base_url" apiOnly providerUrl hideValue "Base address for API requests. Custom addresses are hidden." ∷
  setting "llm.command" commandOnly mandatory showValue "Absolute path of the custom review executable." ∷
  setting "llm.args" commandOnly noArgs hideValue "Arguments passed to the custom review command." ∷
  setting "email.enabled" always mailSwitch showValue "Enable delivery of email notifications." ∷
  setting "email.host" mail mandatory showValue "Outgoing SMTP server." ∷
  setting "email.port" mail mandatory showValue "SMTP connection port." ∷
  setting "email.tls" mail mandatory showValue "Start TLS immediately or upgrade the connection with STARTTLS." ∷
  setting "email.from" mail mandatory hideValue "Sender address for notifications." ∷
  setting "email.to" mail noRecipients hideValue "Notification recipient list." ∷
  setting "email.username" authenticated mandatory hideValue "SMTP login identity." ∷
  setting "email.auth" mail mandatory showValue "SMTP authentication method." ∷
  setting "email.password" passwordAuth mandatory hideValue "Password for SMTP authentication." ∷
  setting "email.daily_report_at" mail noDaily showValue "Local time for daily statistics, in HH:MM format." ∷
  setting "email.timeout_seconds" mail mailTimeout showValue "Seconds allowed for a delivery attempt." ∷
  setting "email.retry_seconds" mail mailRetry showValue "Seconds between delivery attempts." ∷
  setting "email.max_attempts" mail mailAttempts showValue "Maximum delivery attempts per notification." ∷
  setting "email.oauth.provider" oauth mandatory showValue "Provider that issues SMTP access tokens." ∷
  setting "email.oauth.client_id" oauth mandatory hideValue "OAuth application identifier." ∷
  setting "email.oauth.client_secret" oauth unset hideValue "Optional secret for the OAuth application." ∷
  setting "email.oauth.refresh_token" oauth mandatory hideValue "Credential for obtaining fresh access tokens." ∷
  setting "email.oauth.tenant" microsoft mandatory hideValue "Microsoft directory used for token requests." ∷
  setting "email.oauth.scope" microsoft mandatory hideValue "Microsoft SMTP and offline access permissions. Google uses the existing grant." ∷
  []

data Display : Set where
  inactive concealed : Display
  supplied : String → Display
  inherited : Fallback → Display

-- A normalized observation records mode selection, whether a backend
-- overrides the file, and the value supplied in the validated snapshot.
record Observation : Set where
  constructor observed
  field enabled overridden : Bool
        input : Maybe String

choose : Disclosure → Fallback → Observation → Display
choose _ _ (observed false _ _) = inactive
choose _ d (observed true true _) = inherited d
choose _ d (observed true false nothing) = inherited d
choose hideValue _ (observed true false (just _)) = concealed
choose showValue _ (observed true false (just value)) = supplied value

privateInputIrrelevant : ∀ d enabled overridden x y →
  choose hideValue d (observed enabled overridden (just x)) ≡
  choose hideValue d (observed enabled overridden (just y))
privateInputIrrelevant d false _ x y = refl
privateInputIrrelevant d true true x y = refl
privateInputIrrelevant d true false x y = refl

record Row : Set where
  constructor row
  field description : Setting
        display : Display

report : (Setting → Observation) → List Setting → List Row
report snapshot = map (λ s → row s
  (choose (Setting.disclosure s) (Setting.fallback s) (snapshot s)))

allSettingsDescribed : ∀ snapshot settings →
  map Row.description (report snapshot settings) ≡ settings
allSettingsDescribed snapshot [] = refl
allSettingsDescribed snapshot (s ∷ ss) =
  cong (s ∷_) (allSettingsDescribed snapshot ss)
```

## Which settings take effect?

The validated mode determines applicability. A stored OAuth token alone
cannot enable delivery. A local encoder ignores a hosted model name even
when the file contains both. Derive these choices before revealing a value.
The input projection records the presence and scalar spelling from the same
document. The selected fallback names the policy of the corresponding
reader, including the chosen API provider's endpoint and the local encoder.

```agda
module Inspect (core : C.Config) (llm : Maybe J.Llm) (email : N.Config)
               (suppliedValue : String → Maybe String) (blankCache : Bool) where
  isLocal : Bool
  isLocal with C.Config.embed core
  ... | nothing = false
  ... | just e with C.Embeddings.backend e
  ...   | C.local = true
  ...   | _ = false

  useTLS : Bool
  useTLS with C.Database.mode (C.Config.db core)
  ... | C.disable = false
  ... | _ = true

  backend = Data.Maybe.map J.Llm.backend llm

  auth : Maybe N.Auth
  auth with N.Config.enabled email
  ... | true = N.Config.auth email
  ... | false = nothing

  active : Applies → Bool
  active always = true
  active passfile = is-nothing (C.Database.password (C.Config.db core))
  active tls = useTLS
  active embedding = is-just (C.Config.embed core)
  active hosted = is-just (C.Config.embed core) ∧ not isLocal
  active local = isLocal
  active judging = is-just llm
  active codexOnly with backend
  ... | just J.codex = true
  ... | _ = false
  active apiOnly with backend
  ... | just J.api = true
  ... | _ = false
  active commandOnly with backend
  ... | just J.commandMode = true
  ... | _ = false
  active authenticated with auth
  ... | just N.passwordAuth = true
  ... | just N.oauth2 = true
  ... | _ = false
  active mail = N.Config.enabled email
  active passwordAuth with auth
  ... | just N.passwordAuth = true
  ... | _ = false
  active oauth with auth
  ... | just N.oauth2 = true
  ... | _ = false
  active microsoft with auth | Data.Maybe.map N.OAuth.provider (N.Config.oauth email)
  ... | just N.oauth2 | just N.microsoft = true
  ... | _ | _ = false

  override : Fallback → Bool
  override modelChoice = isLocal
  override modelCache = blankCache
  override _ = false

  snapshot : Setting → Observation
  snapshot s = observed (active (Setting.applies s)) (override (Setting.fallback s))
    (suppliedValue (Setting.key s))

  offlineReport : List Row
  offlineReport = report snapshot catalogue
```
