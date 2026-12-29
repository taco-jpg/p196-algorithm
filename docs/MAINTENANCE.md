# Maintaining the research catalog

Use the existing [research guide](RESEARCH_GUIDE.md), [current state](CURRENT_STATE.md)
and [formalization backlog](FORMALIZATION_BACKLOG.md) as the canonical entry points.
The detailed result contracts remain in the Lean registries. The generated
catalog reads those contracts and the research sources; it does not replace them.

## Filing a report or result

Use the [same subject](../reports/README.md) in both trees. Put a short result in `results/<subject>/<subtopic>/` and its longer argument in `reports/<subject>/<subtopic>/`. Name the file after the statement or experiment in lower-case hyphenated words. Keep authorship and prior identifiers in the text. Link the two documents, the exact Lean source when present and the original reproducible evidence. Leave checkpoint manifests and registered module names intact.

The [document migration](history/README.md#find-a-renamed-source) reads its old citation keys from [preservation_changes.json](audit/preservation_changes.json). A moved document must have one destination, and every edited baseline file must retain its original blob identity and reviewed reason. When changing a destination, update relative links and the curated coverage paths, then compare the generated source's status, audit rows and candidate projects with the earlier record.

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

The organization CI job checks the catalog, references, checkpoints, preservation and regression tests on
every push. A change to the verification workflow itself selects the full canonical Lean gate. The Lean job retains its independent source, build, kernel-replay
and endpoint-axiom gates. Update the current checkpoint when an important
conclusion or obligation changes. Do not hand-edit generated catalog outputs.

The source inventory includes every tracked or nonignored file. Its own named
outputs have blank fingerprints to avoid self-reference. Compressed inventory
files are generated with deterministic gzip headers. The source archives they
describe remain immutable.

## Verification evidence

A full active-tree audit is:

```sh
python3 tools/verify.py --report-json /tmp/p196-verification.json
```

Record interrupted or resource-limited runs as incomplete. A Lake build alone
is not the complete trust audit. The [verification guide](VERIFICATION.md) separates
actual build/replay/axiom outcomes from source identity and static checks.
`python3 tools/check_lean_evidence.py` checks whether current mathematical inputs
match the exact recorded source/input manifest; it does not run Lean or accept
changed inputs. The [parallel published binding](audit/publication_current_binding.json) and [its historical navigation](audit/history/navigation_0917.json) remain preserved; their historical-only manifest description does not override this repository's current composed-input contract. The [composition validator](../tools/check_composed_evidence.py)
separately checks the ordered full-base/changed-source evidence against current
sources, registry contracts and global inputs. Its accepted union must preserve
each original execution scope; it does not claim one full execution of the final
tree. The SprintAgent04 provenance-note correction is explicitly distinguished from changes to proof statements or registry contracts in the verification record. Use the [isolated archive runner](ARCHIVE_VERIFICATION.md) for the
historical math bundle, respecting its separate memory and verification scope. The [archive owner ledger](audit/archive_current_owners.json) is a dated observation, not permission to launch another compiler: at `2026-12-24 15:35:00 UTC`, all 14 uncovered packages were already running or queued. Refresh exact ownership before launching; never duplicate a live/queued scope or an accepted package.

## Frozen organization audits

[The accepted f53 baseline](audit/history/navigation_f53d96c.json) retains both successful whole-audit passes at `63de91c7`, together with the exact nine previous navigation bodies and their earlier preservation guards. New e879 navigation replacements guard those accepted bytes. The earlier 7d/8d guards remain historical evidence; they no longer substitute for the current installation guard.

Run the independent audits from the repository root, with output outside the
repository so new audit files do not change the inventory being checked:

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

[The snapshot auditor](../tools/audit_organization_snapshot.py) pins a reviewed
research snapshot, original preservation baseline and expected review/module/
contract counts. The example explicitly selects the reviewed, proof-bound `e879d8e8` source union and its 885 source records; default scope values must remain pinned to their independently reviewed snapshot. Use explicit
`--snapshot` and `--expected-*` arguments only after reviewing the new source scope,
updating the curated mappings and binding exact proof evidence; do not merely
advance the expected numbers until a mismatch disappears. It checks current
source identities, original paths, historical identities, endpoint mappings and
navigation. Exact missing historical blobs may be recovered with
`--fetch-missing-history` when authorized access is available; both recorded Git
and SHA-256 identities must match, and the recovered bytes remain audit output.

[The payload auditor](../tools/audit_catalog_payloads.py) independently compares
the physical inventory, compressed member payloads, generated source/table
coverage and duplicate mappings. Its output is a JSON file; the snapshot auditor's
output is a directory. Neither command compiles Lean or reruns the original
research experiments.

The [final organization workflow](../.github/workflows/organization-final-audit.yml)
runs the frozen integration gates and retains their actual outcomes. Keep the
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
