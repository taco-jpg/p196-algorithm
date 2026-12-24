# Verification and preservation evidence

This directory keeps build evidence, source identity, source-only checks and
organizational preservation checks distinct. None of these records changes a
theorem's hypotheses or supplies a missing decimal return certificate.

| Evidence | Outcome and exact scope |
| --- | --- |
| [Active-tree verification record](../VERIFICATION.md#current-active-verification) | Accepted 4caf binding: 6,660 modules, 535 groups 和 11,690 entries. The fb4 candidate adds one Acceptance module/three endpoints with a successful exact packet gate, but final composed validation/installation remains pending after workspace disconnection. Original report bytes 和 scopes remain preserved. |
| [P8](../../reports/research/P8ReturnReachability/verification.json), [W20 scalar](../../reports/research/W20ScalarT240/verification.json), [W20 triple](../../reports/research/W20OuterTriple/verification.json), [Layered](../../reports/research/LayeredDomainCompleteness/verification.json), [Assembly](../../reports/research/W20Assembly/verification.json) 和 [ChargeQuotient](../../reports/research/W20ScalarT240ChargeQuotient/verification.json) reports | Original source-bound reports retain their selected build/replay scope, complete snapshot hashes 和 observed axioms. The [corrected-scope quotient report](../../reports/research/W20ScalarT240ChargeQuotient/verification-corrected-scope.json) is separately bound to the corrected full baseline. Earlier reports remain preserved; their scopes are not expanded. |
| [Mathematical input manifest](lean_input_manifest.json) | The installed accepted manifest binds 6,897 inputs at 4caf. Final composition for 6,899 fb4 candidate inputs is pending. The exact earlier registry-prose context changes no original report fingerprint or theorem contract. |
| [Historical e891 artifact recovery record](active_ci_artifact_recovery.json) | Both historical canonical verifier phases passed; their original outer jobs failed later in order-sensitive axiom-list binders. A successful independent collector validated exact bytes, source contracts 和 complete phases using allowed sets with duplicate rejection. It did not rerun Lean. |
| [Local full-run attempt](lean_verification.json) | Whole-source rules passed. The fresh local build was stopped when workspace storage filled; this report is explicitly incomplete and is not presented as a local full proof audit. |
| [Archived source rules](archived_source_rules.json) | All 34,867 archived Lean files plus 16 active dependencies pass source-policy, duplicate, root-availability and `P196` import checks. No archived compilation, kernel replay or endpoint audit is claimed. See the [archive guide](ARCHIVED_LEAN.md). |
| [Expanded archive preflight](../archive_verification_evidence.json) | Independently prepared and source-checked all 34,867 archive modules plus all 6,387 active modules: 41,254 modules in 470 groups. Its pinned input/helper fingerprints remain historical evidence; compilation, kernel replay and endpoint audits were not run. Current preparation uses the smaller exact dependency closure through the [canonical runner](../ARCHIVE_VERIFICATION.md). |
| [Archive CI tooling checks](archive_ci_tooling.json) | Package-selection and false-green regression tests, a measured pinned-Lake serialization probe, and a fresh one-module replay with batch size 1. This is software validation, not an archived proof receipt. |
| [Independent archive package continuation](archive_parallel_continuation.json) | Eight packages with artifact-validated receipts cover 1,132 archived modules 和 16 final endpoints. The original K8C010 pilot 和 earlier K7 builds retain their failed outcomes; K7C003's later 32 GiB cold retry also failed at the build stage; replay 和 final endpoint audit did not run. Complete matching receipts for all 31 packages remain necessary. See [current recovery status](../ARCHIVE_VERIFICATION.md#current-continuation-和-failed-build-recovery). |
| [Verifier regression checks](verifier_regression.json) | Actual-Lean fixtures exercise valid proof, missing endpoint, forbidden axiom, compile failure and source-only mode. Source-identity rejection cases and lexical boundary tests are separate software checks, not research results. |
| [Independent organization review](independent_review.json) | Checks mathematical report-body preservation, original/canonical duplicate identity, compatibility paths, preserved corrupt-source bytes, relocated history and displayed endpoint names. |
| [Consolidation verification](consolidation-verification.json) | Full preprocessing comparison for the preserved C++ entry paths and their canonical sources. |

The [verification guide](../VERIFICATION.md#current-active-verification) gives
the current acceptance decision, preserved baseline/extension cohorts, exact-input requirements 和 their limits. The [composition validator](../../tools/check_composed_evidence.py)
checks those requirements against the current tree and retained source reports.
It does not run Lean or synthesize a broader CI execution claim.

The exact phase report, receipt and input manifest from each complete gate are
preserved together in [active_ci_f022633.tar.gz](history/active_ci_f022633.tar.gz),
[active_ci_a91e7be.tar.gz](history/active_ci_a91e7be.tar.gz) and
[active_ci_5eb00f0.tar.gz](history/active_ci_5eb00f0.tar.gz),
[active_ci_7da82f8.tar.gz](history/active_ci_7da82f8.tar.gz),
[composed_active_8acd235.tar.gz](history/composed_active_8acd235.tar.gz) 和
[composed_active_becb524.tar.gz](history/composed_active_becb524.tar.gz) 和
[active_ci_55bc775.tar.gz](history/active_ci_55bc775.tar.gz) 和
[composed_active_e89197c.tar.gz](history/composed_active_e89197c.tar.gz).
The [original binder artifacts](history/scope_binder_original_artifacts.tar.gz) preserve the later failed receipt-binding jobs alongside their successful verifier phases.
These verification-history archives contain no additional mathematical source.
The earlier scheduled receipt and incomplete local attempts retain their actual
outcomes. Navigation edits do not alter proof inputs; edits to registered scope text require matching verification because registry files are mathematical inputs.

Check source identity locally:

```bash
python3 tools/check_lean_evidence.py
```

That command checks bytes against the recorded verification input manifest; it does not run
Lean. Any new, missing or changed mathematical input invalidates the match and
requires fresh verification. The normal full gate remains:

```bash
python3 tools/verify.py --report-json /tmp/p196-verification.json
```

For an explicitly limited source-policy check, use `--rules-only`. Its output and
JSON report state that compilation, kernel replay and endpoint audits were not run.
Avoid interpreting a successful source-only check, a saved archive, or a matching
filename as a proof verification result.
