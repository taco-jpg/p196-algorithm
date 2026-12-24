# Verification and preservation evidence

This directory keeps build evidence, source identity, source-only checks and
organizational preservation checks distinct. None of these records changes a
theorem's hypotheses or supplies a missing decimal return certificate.

| Evidence | Outcome and exact scope |
| --- | --- |
| [Historical original active-tree CI evidence](lean_ci_verification.json) | Successful scheduled full verification of all 6,387 active Lean modules, 469 registered groups and 10,671 endpoint entries. The CI run validated 6,381 matching prior kernel-replay records and freshly replayed six modules. |
| [Current active coverage](../verification_evidence.json) | Full baseline: 6,387 modules/469 groups/10,671 entries. Thirteen unique extensions bring coverage to 6,458 modules and 10,974 entries. Latest assembly/pairing scope: 5 additions/2 groups/43 endpoints, with 0 fresh replays and 5 accepted unchanged keys. Complete-return and all-time-safety implications still require an actual accepted cap. |
| [Historical mathematical input manifest](lean_input_manifest.json) | All 6,558 active sources, registry files and Lake/toolchain configuration files were individually matched at the recorded verification baseline. The later `f0226331` correction to `SprintAgent04.note` changes registry bytes; the original manifest remains pinned and its strict comparison reports that difference. Navigation Markdown is not a mathematical build input. |
| [Local full-run attempt](lean_verification.json) | Whole-source rules passed. The fresh local build was stopped when workspace storage filled; this report is explicitly incomplete and is not presented as a local full proof audit. |
| [Completed integration checks](../verification_evidence.json) | Preserves the interrupted earlier attempt, the completed pre-update changed-only run, and completed post-`c63dd067` and post-`2de0a982` runs. Each completed integration gate passed all source rules with zero changed build/replay targets and zero endpoint audits; none is a fresh full proof audit. |
| [Archived source rules](archived_source_rules.json) | All 34,867 archived Lean files plus 16 active dependencies pass source-policy, duplicate, root-availability and `P196` import checks. No archived compilation, kernel replay or endpoint audit is claimed. See the [archive guide](ARCHIVED_LEAN.md). |
| [Expanded archive preflight](../archive_verification_evidence.json) | Independently prepared and source-checked all 34,867 archive modules plus all 6,387 active modules: 41,254 modules in 470 groups. Its pinned input/helper fingerprints remain historical evidence; compilation, kernel replay and endpoint audits were not run. Current preparation uses the smaller exact dependency closure through the [canonical runner](../ARCHIVE_VERIFICATION.md). |
| [Archive CI tooling checks](archive_ci_tooling.json) | Package-selection and false-green regression tests, a measured pinned-Lake serialization probe, a fresh one-module replay with batch size 1, and the historical 62-endpoint/progress-cache candidate checks, with the current canonical runner review recorded separately. This is software validation, not an archived proof receipt. |
| [Verifier regression checks](verifier_regression.json) | Actual-Lean fixtures exercise valid proof, missing endpoint, forbidden axiom, compile failure and source-only mode. Source-identity rejection cases and lexical boundary tests are separate software checks, not research results. |
| [Independent organization review](independent_review.json) | Checks mathematical report-body preservation, original/canonical duplicate identity, compatibility paths, preserved corrupt-source bytes, relocated history and displayed endpoint names. |
| [Consolidation verification](consolidation-verification.json) | Full preprocessing comparison for the preserved C++ entry paths and their canonical sources. |
| [Original-tree preservation](../PRESERVATION.md) and [reviewed changes](preservation_changes.json) | Accounts for every original Git blob, the 91 one-to-one computation-package moves, and each reviewed content repair. This is preservation evidence, not a mathematical theorem. |
| [Checkpoint reconciliation](../CHECKPOINTS.md) | Separates saved research manifests, actual reproduction outcomes and unavailable historical inputs. |
| [U32 bounded reproduction](../../calculation/new_structures/U32/reproduction_receipt.json) | Completed finite census, independent carry comparisons and cut-charge checks. The original damaged source and numerical CSV remain preserved; the 64 historical bigint controls remain unreproduced. |

The archive runner's temporary registry explicitly maps all **62** final ancestry
and prefix-exclusion theorems across its 31 roots. Its source-only report records
that coverage; actual archived endpoint-axiom execution remains **not run**.
The additional preparation regression checks the previously unprinted ancestry
family rather than relying only on the archive's 31 old `#print axioms` lines.
The current package workflow uses strict current-input cache and receipt identities.
The earlier candidate bridge remains historical and is not installed after the
verifier changed. The [archive guide](ARCHIVED_LEAN.md) explains the complete
62-endpoint acceptance boundary and the required successful package aggregation.

The original historical full CI run is
[51393808827](https://github.com/taco-jpg/p196-algorithm/actions/runs/51393808827),
at commit `ea18ac1eb5d763ab991e3bfd3cfe5c13d308decc`. Its `lean/` Git tree is
identical to the organization baseline `83dc1c40f76e8377d287d416f95efc83adcfbbb8`.
The input manifest pins that historical byte identity. The later `f0226331`
correction to `SprintAgent04.note` changes `lean/registry.json` while leaving its
module, root and endpoint contract unchanged. The original manifest is retained,
so its strict source-identity comparison reports this registry difference. The
newer verification scope and actual outcomes belong in the [current verification
record](../VERIFICATION.md); the historical receipt is not rewritten to imply a
fresh build. Navigation Markdown remains outside the mathematical input set.

Inspect the historical identity locally (the documented metadata corrections and P8/V3 additions now differ):

```bash
python3 tools/check_lean_evidence.py
```

That command checks bytes against the recorded full CI input set; it does not run
Lean. Any new, missing or changed mathematical input invalidates the match and
requires fresh verification. The normal full gate remains:

```bash
python3 tools/verify.py --report-json /tmp/p196-verification.json
```

For an explicitly limited source-policy check, use `--rules-only`. Its output and
JSON report state that compilation, kernel replay and endpoint audits were not run.
Avoid interpreting a successful source-only check, a saved archive, or a matching
filename as a proof verification result.
