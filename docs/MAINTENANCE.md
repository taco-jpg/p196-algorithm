# Maintaining the research catalog

Use the existing [research guide](RESEARCH_GUIDE.md), [current state](CURRENT_STATE.md)
and [formalization backlog](FORMALIZATION_BACKLOG.md) as the canonical entry points.
The detailed result contracts remain in the Lean registries. The generated
catalog reads those contracts and the research sources; it does not replace them.

## Documentation language

Maintained documentation and generated pages are written in English. Run
`python3 tools/check_documentation_language.py --check` with the other maintenance
checks. The dedicated documentation workflow runs this check on every pull
request and push to `main`; mathematical Unicode is permitted.

The [registry prose translations](registry_english.json) bind English display
text to exact original registry values. The original registries remain unchanged
verification inputs. The catalog uses the translated prose without changing
modules, endpoints, assumptions, or proof status.

The [frozen-document register](audit/documentation_language_exceptions.json)
identifies exact historical source snapshots with separate English reading
copies. Each original has an individually checked SHA-256. Catalog excerpts name
their English text source separately from the original evidence identity.
Directory-wide language exceptions are not permitted.

## Before adding a result

Search the [research index](RESEARCH_INDEX.md), the backlog and the existing
statement-level paper audits. Check the actual hypotheses and endpoints before
introducing another result name. A special case should point to its general
theorem unless a new mathematical bridge is necessary.

Record the claim, assumptions, relationship to 196 or general decimal existence,
paper argument, exact Lean mapping, reproduction recipe and remaining gaps.
Preserve bounds and failed controls. A matching filename or a compiling support
lemma is not complete coverage of a paper.

The curated input [coverage_annotations.json](catalog/coverage_annotations.json)
records reviewed exceptions, corrections, overlap groups and exact remaining
obligations. Unmatched sources remain in the review queue. Do not rewrite an
uncertain historical claim into a stronger statement merely because a related
theorem later appeared.

## Regenerate and check

From the repository root:

```sh
python3 tools/research_catalog.py --write
python3 -m unittest discover -s tools -p 'test_*.py'
python3 tools/research_catalog.py --check
python3 tools/check_references.py --check
python3 tools/audit_checkpoints.py --check
python3 tools/audit_preservation.py --check
python3 tools/verify.py --changed origin/main
```

The [maintained verification workflow](../.github/workflows/verify.yml) configures
its organization job for pushes to `main`, scheduled runs and manual dispatch.
It checks repository layout, exact physical migration, catalog, references,
checkpoints, preservation and tooling regression tests. Its separate Lean job
retains the independent source, build, kernel-replay and endpoint-axiom gates;
a change to that workflow selects the full canonical Lean gate. These are
configured requirements. Treat current native acceptance as pending until the
exact current-input build, replay and axiom receipts have been accepted. Update the current checkpoint when an important
conclusion or obligation changes. Do not hand-edit generated catalog outputs.

The source inventory includes every tracked or nonignored file. Its own named
outputs have blank fingerprints to avoid self-reference. Compressed inventory
files are generated with deterministic gzip headers. The source archives they
describe remain immutable.

## Verification evidence

Run the complete current verifier from the repository root:

```sh
python3 tools/verify.py
```

To retain a machine-readable report of that full invocation:

```sh
python3 tools/verify.py --report-json /tmp/p196-verification.json
```

Record interrupted or resource-limited runs as incomplete. A Lake build alone
is not the complete trust audit. The [verification guide](VERIFICATION.md) separates
actual build/replay/axiom outcomes from source identity and static checks.
`python3 tools/check_lean_evidence.py` checks whether current mathematical inputs
match the exact recorded source/input manifest. It does not run Lean or establish
that an original build, replay or endpoint audit passed.

Public namespace changes and their consumer updates alter existing mathematical
inputs. Every affected module requires compilation, official kernel replay and
registered-endpoint axiom audits under its new identity. Complete current coverage
may be established by one successful full invocation on the exact current inputs,
or by the unchanged [composition validator](../tools/check_composed_evidence.py)
accepting a successful full baseline and separately verified, source-bound delta
reports with `--baseline`, `--extension` and `--include-inputs`. Every current
module and endpoint must belong to an accepted original execution scope. A changed
namespace or import cannot inherit an old receipt by a path substitution.

Retain each original report, exact checked candidate, source seal, runtime,
phase receipts, raw logs and provider/artifact custody. The current native files
must match the complete input map validated by the canonical composition and
source-identity consumers. Bind the later final staged tree separately. A composed
validation is not one full-mode execution of that final tree. Invoke any separately
reviewed retained-evidence control through its actual source and custody binding.
Current acceptance remains pending until those original outcomes and the exact
current coverage are accepted as described in [the verification guide](VERIFICATION.md).

The [parallel published binding](audit/publication_current_binding.json) and
[its historical navigation](audit/history/navigation_0917.json) remain preserved.
Their historical scopes remain distinct from current acceptance; eligibility for
composition still requires the validator's unchanged source-equality rules.

The SprintAgent04 provenance-note correction is explicitly distinguished from changes to proof statements or registry contracts in the verification record. Use the [isolated archive runner](archive/VERIFICATION.md) for the
historical math bundle, respecting its separate memory and verification scope. The [archive owner ledger](audit/archive_current_owners.json) is a dated observation, not permission to launch another compiler: at `2026-12-24 15:35:00 UTC`, all 14 uncovered packages were already running or queued. Refresh exact ownership before launching; never duplicate a live/queued scope or an accepted package.

## Frozen organization audits

Commands and counts in this section describe the named frozen audit contexts. Reproduce them only with their recorded source and evidence bindings. They remain historical checks; the namespace-modified source follows the full-current route above.

[The accepted f53 baseline](audit/history/navigation_f53d96c.json) retains both successful whole-audit passes at `63de91c7`, together with the exact nine previous navigation bodies and their earlier preservation guards. New e879 navigation replacements guard those accepted bytes. The earlier 7d/8d guards remain historical evidence; they no longer substitute for the current installation guard.

The two earlier f53/`63de91c7` passes above remain evidence for their exact
original audit scope. They do not establish the original wrapper outcome or
current native acceptance. The following unchanged command block is a historical
recipe from repository context `517b895d18591aaa1fb7730d1e016de89cc23153`.
Its `e879d8e8` snapshot and recorded counts retain that historical meaning.
Use the separate current-interface instruction below to request a historical
replay, with output outside the repository:

```sh
python3 tools/check_lean_evidence.py
python3 tools/check_composed_evidence.py
python3 tools/audit_organization_snapshot.py \
  --output /tmp/p196-organization-audit \
  --snapshot e879d8e8ca113534f8f0ad56649d1719d42c3b74 \
  --expected-reviews 885 --expected-clusters 19 \
  --expected-modules 6905 --expected-projects 570 \
  --expected-endpoint-entries 12300 --expected-inputs 7177
python3 tools/audit_catalog_payloads.py --output /tmp/p196-catalog-payload-audit.json
```

[The snapshot auditor](../tools/audit_organization_snapshot.py) now requires an
explicit original repository context for historical replay. Separately from
the preserved recipe above, its current interface accepts
`--historical-context 517b895d18591aaa1fb7730d1e016de89cc23153` together with the
same historical `--snapshot` and `--expected-*` arguments and external output
path. This selects an isolated view of the immutable original517 tree and runs
the unchanged original auditor there. All snapshot, baseline and count values
remain historical parameters; keep defaults pinned to their independently
reviewed scope. The wrapper records the actual outcome in
`/tmp/p196-organization-audit/historical_source_audit.json`. Retaining this
recipe does not establish a successful historical run. Current layout,
source/registry/import, catalog, reference, preservation and native Lean gates
remain separate requirements. Exact missing historical blobs may be recovered with
`--fetch-missing-history` when authorized access is available; both recorded Git
and SHA-256 identities must match, and the recovered bytes remain audit output.

[The payload auditor](../tools/audit_catalog_payloads.py) independently compares
the physical inventory, compressed member payloads, generated source/table
coverage and duplicate mappings. Its output is a JSON file; the snapshot auditor's
output is a directory. Neither command compiles Lean or reruns the original
research experiments.

The [frozen organization workflow](history/infrastructure/workflows/audit-repository-organization.yml)
and its [original gate wrapper](history/infrastructure/organization-audits/run_organization_audits.py)
preserve their exact historical source bytes and recorded execution contexts,
including fixed snapshot semantics. The wrapper matches original517; the workflow
is preserved from the reviewed migration preimage and retains its original
publication guard. Their archive locations are storage only;
they grant no current execution eligibility, including execution with a
relocated `ROOT`. The original wrapper execution status remains unknown.
The [workflow archival decision](audit/migrations/reviews/verification-infrastructure/organization-workflow-archival-decision.json)
and its [helper disposition supplement](audit/migrations/reviews/verification-infrastructure/organization-audit-helper-archival-disposition.json)
record the reviewed storage changes; the supplement relocates the unchanged
helper after its caller census. Keep the
[guarded source-merge manifest](audit/organization_merge_sources.json),
[guarded navigation manifest](audit/organization_merge_navigation.json) and
[independent scope-review record](audit/independent_review.json) with their exact
before/after identities. Apply a reviewed replacement only to its expected input;
preserve original source text and earlier failed/preparation receipts. A passing
catalog or metadata gate cannot replace an original proof receipt.

## Consolidation and history

Keep Lean paths stable unless a move has a clear benefit and all imports,
registries and reproduction commands are repaired. Preserve unique unsuccessful
research and its exact scope. For byte-identical executable sources, retain a
compatibility entry point only after checking that the original invocation and
compiled translation unit remain valid. The [consolidation manifest](consolidation.json)
records the canonical targets and original fingerprints used here.

Use relative links for current sources and immutable Git references for historical
material. State when an output is unavailable; do not invent a replacement.
Recheck `main` before publication, incorporate concurrent work, regenerate affected
indexes and repeat the necessary checks. Preserve the existing canonical catalog
instead of adding a competing index system.

The [preservation receipt](PRESERVATION.md) accounts for every file at the original
audit baseline. Review and explain an intentional edit before updating its exact
hash there; an unexplained bulk hash refresh defeats that check. The [checkpoint
audit](CHECKPOINTS.md) separates current obligations from dated and superseded
claims while retaining the original research history.

## Publishing the complete generated catalog

The generated-file set is defined once in `research_catalog.OUTPUTS`. Publication workflows use that tuple for staging and generated-conflict allowlists, so a later catalog output cannot be omitted by an old copied list. After regeneration and the normal checks, the existing publication step stages the canonical set with:

```sh
python3 -c 'import subprocess, sys; sys.path.insert(0, "tools"); from research_catalog import OUTPUTS; subprocess.run(["git", "add", "--", *OUTPUTS], check=True)'
```

Stage the explicitly reviewed source and report paths required by the particular publication as well. Preserve the canonical verification command, its complete dependency selection and the nonforce publication check. The maintained workflows retain their original proof gates, report paths, permissions and resource limits.

## Immutable checkpoint prose after a status correction

An original source manifest keeps its original byte contract. When a reviewed current-status section changes a frozen Markdown note, add an explicit exact document binding in `tools/audit_checkpoints.py`: pin the original manifest, immutable commit, document SHA256, Git blob and byte count. The historical exception is limited to those named Markdown entries; unchanged Lean/data payloads still check current bytes. Run the focused rejection fixtures and regenerate `docs/audit/checkpoint_audit.json` / `docs/audit/frozen_source_map.tsv` through the existing checkpoint command. Never edit the generated TSV to waive a digest failure or infer compiler acceptance from a historical source hash.
