# Verification and preservation evidence

This directory keeps build evidence, source identity, source-only checks and
organizational preservation checks distinct. None of these records changes a
theorem's hypotheses or supplies a missing decimal return certificate.

| Evidence | Outcome and exact scope |
| --- | --- |
| [Full active-tree CI evidence](lean_ci_verification.json) | Successful scheduled full verification of all 6,387 active Lean modules, 469 registered groups and 10,671 endpoint entries. The CI run validated 6,381 matching prior kernel-replay records and freshly replayed six modules. |
| [Mathematical input manifest](lean_input_manifest.json) | All 6,558 active sources, registry files and Lake/toolchain configuration files were individually matched to the verified baseline. The new navigation Markdown is not a mathematical build input. |
| [Local full-run attempt](lean_verification.json) | Whole-source rules passed. The fresh local build was stopped when workspace storage filled; this report is explicitly incomplete and is not presented as a local full proof audit. |
| [Archived source rules](archived_source_rules.json) | All 34,867 archived Lean files plus 16 active dependencies pass source-policy, duplicate, root-availability and `P196` import checks. No archived compilation, kernel replay or endpoint audit is claimed. See the [archive guide](ARCHIVED_LEAN.md). |
| [Expanded archive preflight](../archive_verification_evidence.json) | Independently prepared and source-checked all 34,867 archive modules plus all 6,387 active modules: 41,254 modules in 470 groups. Its pinned input/helper fingerprints remain historical evidence; compilation, kernel replay and endpoint audits were not run. Current preparation uses the smaller exact dependency closure through the [canonical runner](../ARCHIVE_VERIFICATION.md). |
| [Archive CI tooling checks](archive_ci_tooling.json) | Package-selection and false-green regression tests, a measured pinned-Lake serialization probe, and a fresh one-module replay with batch size 1. This is software validation, not an archived proof receipt. |
| [Verifier regression checks](verifier_regression.json) | Actual-Lean fixtures exercise valid proof, missing endpoint, forbidden axiom, compile failure and source-only mode. Source-identity rejection cases and lexical boundary tests are separate software checks, not research results. |
| [Independent organization review](independent_review.json) | Checks mathematical report-body preservation, original/canonical duplicate identity, compatibility paths, preserved corrupt-source bytes, relocated history and displayed endpoint names. |
| [Consolidation verification](consolidation-verification.json) | Full preprocessing comparison for the preserved C++ entry paths and their canonical sources. |

The full successful CI run is
[51393808827](https://github.com/taco-jpg/p196-algorithm/actions/runs/51393808827),
at commit `ea18ac1eb5d763ab991e3bfd3cfe5c13d308decc`. Its `lean/` Git tree is
identical to the organization baseline `83dc1c40f76e8377d287d416f95efc83adcfbbb8`.
The input manifest confirms that the organizational edits preserve the mathematical
build inputs. The complete future `lean/` directory tree also contains a new README,
so compare the mathematical input manifest rather than treating that documentation
addition as a proof-source change.

Check source identity locally:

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
