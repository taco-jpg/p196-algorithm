# Maintaining the research catalog

Use the existing [research guide](RESEARCH_GUIDE.md), [current state](CURRENT_STATE.md)
and [formalization backlog](FORMALIZATION_BACKLOG.md) as the canonical entry points.
The detailed result contracts remain in the Lean registries. The generated
catalog reads those contracts and the research sources; it does not replace them.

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
`python3 tools/check_lean_evidence.py` intentionally compares against the
[historical single-run input manifest](audit/lean_input_manifest.json). It does
not run Lean or evaluate the later composed evidence union. Valid later additions
therefore produce an identity mismatch against that older snapshot; this alone
is not a failed Lean proof. Use the [latest completed binding](audit/final_concurrent_intake_binding.json)
for the documented 6,812-module scope at 94b92183 and its exact retained canonical reports.
The historical manifest remains unchanged rather than being relabeled as a new
single full run. The SprintAgent04 provenance-note correction is explicitly distinguished from changes to proof statements or registry contracts in the verification record. Use the [isolated archive runner](ARCHIVE_VERIFICATION.md) for the
historical math bundle, respecting its separate memory and verification scope.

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

The generated-file set is defined once in `research_catalog.OUTPUTS`. Publication workflows use that tuple for staging 和 generated-conflict allowlists, so a later catalog output cannot be omitted by an old copied list. After regeneration 和 the normal checks, the existing publication step stages the canonical set with:

```sh
python3 -c 'import subprocess, sys; sys.path.insert(0, "tools"); from research_catalog import OUTPUTS; subprocess.run(["git", "add", "--", *OUTPUTS], check=True)'
```

Stage the explicitly reviewed source 和 report paths required by the particular publication as well. Preserve the canonical verification command, its complete dependency selection 和 the nonforce publication check. The maintained workflows retain their original proof gates, report paths, permissions 和 resource limits.
