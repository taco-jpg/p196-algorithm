# Verification evidence

## Current active verification

**Latest candidate:** `fb4abfdf` contains 6,661 modules, 536 groups, 11,693 endpoint entries 和 6,899 mathematical inputs. The final Acceptance packet passed its own canonical verifier, source/artifact binding finished 和 59 checker tests passed. Workspace disconnection occurred before the final strict composition result could be collected or installed. Therefore complete current-candidate acceptance remains pending; the last installed accepted composition is the exact 4caf universe below.

Research snapshot [`4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13`](https://github.com/taco-jpg/p196-algorithm/tree/4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13), with the documented ScalarPairing 和 PeriodicCapGluing scope corrections, has **complete exact-source build, kernel-replay 和 endpoint-audit coverage: 6,660 active modules, 535 groups, 11,690 endpoint entries 和 6,897 mathematical inputs**. One full base 和 three exact checked extensions supply this coverage. There was no single full execution of the final 6,660-module tree.

| Evidence cohort | Exact completed scope |
| --- | --- |
| Full base `7550153f94807472bd14f5d9e4dcd6a6d94677b0` | [Run 51549415792](https://github.com/taco-jpg/p196-algorithm/actions/runs/51549415792), [job 159317484226](https://github.com/taco-jpg/p196-algorithm/actions/runs/51549415792/job/159317484226): 6,578 modules, 517 groups 和 11,488 endpoint entries; 6,297 matching accepted replay keys 和 281 fresh replays. |
| Cumulative extension `7f20009aa6a8733109ac593740d57d9a2a535654` against that full base | [Run 51559390597](https://github.com/taco-jpg/p196-algorithm/actions/runs/51559390597), [job 159350563581](https://github.com/taco-jpg/p196-algorithm/actions/runs/51559390597/job/159350563581): 62 selected modules, 17 contracts 和 175 endpoint entries; 61 matching accepted keys 和 one fresh replay. |
| Retained FourthDomains extension `ce08abdc8fb38df160bf546bd282d8dcaf24864a` against `56820e91` | [Run 51559172798](https://github.com/taco-jpg/p196-algorithm/actions/runs/51559172798), [job 159349843207](https://github.com/taco-jpg/p196-algorithm/actions/runs/51559172798/job/159349843207): 15 selected modules, one group 和 23 endpoints; 15 matching accepted keys 和 zero fresh replays. |
| Retained BooleanCertificate extension `41df88515639f3ce8e5b6cc07602ce235885f15f` against `ea9e7f08` | [Run 51560311242](https://github.com/taco-jpg/p196-algorithm/actions/runs/51560311242), [job 159353627565](https://github.com/taco-jpg/p196-algorithm/actions/runs/51560311242/job/159353627565): six selected modules, one group 和 21 endpoints; six fresh replays 和 no reused keys. |
| Strictly bound current union | 6,660 modules, 535 groups, 11,690 endpoint entries (11,093 distinct names) 和 6,897 exact mathematical inputs. All four canonical verifier jobs 和 their publication/binding steps succeeded. |

The extensions cover 82 added modules 和 one unchanged overlap, `UniformCapGluing.SixChecker`. The 62-module cumulative selection checks the current extended UniformCapGluing contract, the six-endpoint RootThird project 和 the other then-new contracts. FourthDomains 和 BooleanCertificate each retain their own exact later source snapshots 和 endpoint audits. No duplicate Lean run was performed to assemble this evidence.

The two later original reports retain the earlier wording of two registry scope fields. The corrected ScalarPairing 和 PeriodicCapGluing contracts were already audited in the full/combined gates. The [pinned registry-context record](audit/registry_metadata_context_4caf3a4.json) binds only those exact prose differences, checking every other source, contract 和 global input. Original report bytes, fingerprints 和 artifacts are unchanged. This is a narrowly checked context relationship, not permission to substitute an unaudited theorem contract.

The Boolean workflow created a reconciliation commit before invoking the verifier: its trigger `2199d728a2e09460b6580200967b923da4925025` differs from the exact checked source `41df88515639f3ce8e5b6cc07602ce235885f15f`. The source-bound receipt records the checked commit. Earlier Fourth OOM/elaboration failures 和 the export-parser failure after the original cf919 proof pass remain distinct historical outcomes in [the source report](../reports/W20ScalarT240FourthDomains.md).

The [active receipt](audit/lean_ci_verification.json), [complete input manifest](audit/lean_input_manifest.json), [cumulative report](audit/history/extension_56820e9_report.json), [Fourth report](../reports/research/W20ScalarT240FourthDomains/verification.json) 和 [Boolean report](../reports/research/Actual196BooleanCertificate/verification.json) preserve the exact accepted scopes. Original artifacts are retained for the [full base](audit/history/active_ci_7550153_artifact.zip), [cumulative extension](audit/history/extension_56820e9_artifact.zip), [Fourth packet](audit/history/fourth_ce08abd_artifact.zip) 和 [Boolean packet](audit/history/boolean_41df885_artifact.zip). [Original workflow records](audit/history/retained_4caf_workflow_records.tar.gz) preserve the checked-source/trigger distinction.

The [accepted 56820 composition](audit/history/composed_active_56820e9.tar.gz) 和 every earlier accepted or failed stage remain preserved below. The full base covers the separately documented upstream WidthFourFrames proof repair; the organizer changed no mathematical proof source. Active acceptance neither verifies the separate historical archive nor supplies a satisfying Boolean invariant, accepted decimal cap or P196 verdict.

## Pending fb4 Acceptance composition

[The original source-bound Acceptance report](../reports/research/W20ScalarT240Acceptance/verification.json) at `92b132fd24e822fe66b126212211f4af77851e6e` passed against `4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13`: one selected module, one group 和 three endpoints, with one matching accepted replay key 和 zero fresh replays. [Run 51561725820](https://github.com/taco-jpg/p196-algorithm/actions/runs/51561725820), [job 159358358832](https://github.com/taco-jpg/p196-algorithm/actions/runs/51561725820/job/159358358832), succeeded. [The earlier 6cca report](../reports/research/W20ScalarT240Acceptance/original-6cca3861-verification.json) preserves its fresh replay.

Its final union target is 6,661 modules, 536 groups, 11,693 endpoint entries (11,096 distinct names) 和 6,899 mathematical inputs. Final strict validation/installation must complete before this target replaces the accepted 4caf receipt. This is an evidence-integration task; no duplicate proof run, new cap candidate or mathematical claim is supplied.

## Historical accepted active coverage at 56820e91

Historical research snapshot [`56820e91df06aeb21b2b03c57011c094828f2862`](https://github.com/taco-jpg/p196-algorithm/tree/56820e91df06aeb21b2b03c57011c094828f2862), with the documented ScalarPairing 和 PeriodicCapGluing registry-scope corrections, has **complete exact-source build, kernel-replay 和 endpoint-audit coverage**: **6,639 active modules, 533 registry groups, 11,646 endpoint entries 和 6,874 mathematical inputs**. Coverage combines one full base with one exact cumulative extension; there was no single full execution of the final 6,639-module tree.

| Evidence cohort | Exact completed scope |
| --- | --- |
| Full base `7550153f94807472bd14f5d9e4dcd6a6d94677b0` | [Run 51549415792](https://github.com/taco-jpg/p196-algorithm/actions/runs/51549415792), [job 159317484226](https://github.com/taco-jpg/p196-algorithm/actions/runs/51549415792/job/159317484226): all rules, build, replay 和 endpoint audit passed for 6,578 modules, 517 groups 和 11,488 entries; 281 fresh replays 和 6,297 matching accepted keys. |
| Cumulative extension `7f20009aa6a8733109ac593740d57d9a2a535654`, checked against that same full base | [Run 51559390597](https://github.com/taco-jpg/p196-algorithm/actions/runs/51559390597), [job 159350563581](https://github.com/taco-jpg/p196-algorithm/actions/runs/51559390597/job/159350563581): all-source rules across 6,639 modules; 62 selected modules built/replayed 和 17 contracts/175 endpoint entries audited; 61 matching accepted keys 和 one fresh replay. |
| Strictly bound current union | 6,639 modules, 533 groups, 11,646 endpoint entries (11,049 distinct names) 和 6,874 exact source/contract/toolchain inputs. Both outer jobs 和 receipt binders passed. |

The 62-module extension selection contains 61 modules added since the full base 和 one unchanged overlap module, `UniformCapGluing.SixChecker`. It audits the current extended UniformCapGluing contract 和 every newly added contract, including the six-endpoint RootThird project. Intermediate contract versions are not substituted for the final inputs.

The [active receipt](audit/lean_ci_verification.json), [complete input manifest](audit/lean_input_manifest.json), [exact cumulative report](audit/history/extension_56820e9_report.json) 和 [original artifact ZIP](audit/history/extension_56820e9_artifact.zip) preserve this binding. Both organizer registry corrections change scope prose only, but their exact bytes are verified contract inputs. Earlier accepted compositions 和 failed historical wrappers remain preserved below.

The full base also covers the upstream WidthFourFrames proof repair; the original literal frame data 和 public theorem statement remain unchanged. This separate upstream repair does not introduce an organizer proof change. Current active acceptance does not verify the independent historical archive or supply an accepted decimal cap.

## Historical accepted active coverage at cfa00c67

The exact cfa00 universe passed as **6,634 modules, 532 groups, 11,638 endpoint entries 和 6,868 bound mathematical inputs**, using the successful full source `7550153f94807472bd14f5d9e4dcd6a6d94677b0` plus combined extension `0ffcb018082e4c1fecbbb8222ec04131840f3646`.

[Run 51557391448](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557391448), [job 159343877326](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557391448/job/159343877326), passed the unchanged verifier 和 its binder. It checked source rules across 6,634 modules, built/replayed **57 selected modules**, 和 audited **16 groups/167 endpoint entries**. There were **54 fresh replays 和 3 matching accepted keys**. The selection contains 56 modules added since the full base, including PairedEndSupport, plus one unchanged overlap module, `UniformCapGluing.SixChecker`. Therefore 57 selected modules is not a claim of 57 new source modules.

[The exact cfa report](audit/history/extension_cfa00c6_report.json), [original artifact ZIP](audit/history/extension_cfa00c6_artifact.zip) 和 [preserved composition](audit/history/composed_active_cfa00c6.tar.gz) retain that cohort. The full base's 6,578 modules, 517 groups, 11,488 entries, 281 fresh replays 和 6,297 accepted keys remain detailed in the df040 history below. UniformCapGluing's extended contract 和 both organizer scope-prose corrections were bound explicitly. This accepted composition was not one full execution of the final cfa00 tree.

## Historical accepted active coverage at df040211

Historical research snapshot [`df040211b2bfb2d518ac6ef309928368ec0a9bc9`](https://github.com/taco-jpg/p196-algorithm/tree/df040211b2bfb2d518ac6ef309928368ec0a9bc9), with the documented ScalarPairing registry-scope correction, has **complete exact-source coverage from a full base gate plus one exact additive extension**: **6,579 active modules, 518 registry groups, 11,492 endpoint entries 和 6,799 mathematical inputs**. Each receipt retains its actual execution scope; there was no single full execution of the final 6,579-module tree.

| Evidence cohort | Completed scope |
| --- | --- |
| Full a717 base, source `7550153f94807472bd14f5d9e4dcd6a6d94677b0` | [Run 51549415792](https://github.com/taco-jpg/p196-algorithm/actions/runs/51549415792), [job 159317484226](https://github.com/taco-jpg/p196-algorithm/actions/runs/51549415792/job/159317484226): complete source rules, build, kernel replay 和 endpoint audit passed for 6,578 modules, 517 groups 和 11,488 entries. **281 fresh replays 和 6,297 matching accepted keys.** The outer job 和 its binder also succeeded. |
| Exact PairedEndSupport extension, source `1113e2bf63df862486fbf0240aa79b0db4c7403d` | [Run 51552456023](https://github.com/taco-jpg/p196-algorithm/actions/runs/51552456023), [job 159327573507](https://github.com/taco-jpg/p196-algorithm/actions/runs/51552456023/job/159327573507): all-source rules for 6,579 modules; one selected module 和 one group/four endpoints passed; one matching accepted replay key 和 zero fresh replays. |
| Exact df040 union | 6,579 modules, 518 groups, 11,492 endpoint entries 和 6,799 individually bound mathematical inputs. The extension adds exactly the paired source module 和 registry contract to the complete base. |

The [preserved df040 composition](audit/history/composed_active_df04021.tar.gz) retains the exact receipt 和 complete input manifest binding these actual reports to that historical source universe. The [corrected-scope paired report](../reports/research/W20PairedEndSupport/verification-corrected-scope.json) preserves its one-module selection. Its original [fresh replay receipt](../reports/research/W20PairedEndSupport/verification-fresh-c9b315c5.json) remains a separate earlier execution.

The new full gate covers the upstream `WidthFourFrames.lean` proof repair. Its literal 76-frame data, `actualFrame` definition 和 public `frames_checked` statement remain identical; 76 small private kernel checks replace the monolithic proof. The [repair report](../results/WidthFourFrameCertificateRepair.md) retains that provenance. This is an upstream proof repair, separate from the organizer's documentation changes. The ScalarPairing registry correction is also included as a fingerprinted contract input.

The [research state](CURRENT_STATE.md) explains the theorem scopes. Conditional cap-to-orbit bridges still require an accepted cap. Earlier successful, failed 和 interrupted stages remain preserved below; the current success does not rewrite their outcomes. The historical archive is a separate source universe 和 remains only partially verified.

## Historical accepted active coverage at e89197c

The exact historical e891 mathematical inputs have **complete coverage from a full corrected-scope verification plus one exact additive extension**: **6,459 active modules, 496 registry groups, 10,978 endpoint entries 和 6,657 mathematical inputs**. This binds research snapshot [`e89197caefb9cf582d85de68a9eca6712e29a28f`](https://github.com/taco-jpg/p196-algorithm/tree/e89197caefb9cf582d85de68a9eca6712e29a28f) together with the documented ScalarPairing registry-scope correction.

The full canonical verifier passed at source `55bc77544ec2d0e22f327e8c07747779175149b5` in [run 51544169916](https://github.com/taco-jpg/p196-algorithm/actions/runs/51544169916), [job 159300110002](https://github.com/taco-jpg/p196-algorithm/actions/runs/51544169916/job/159300110002). The exact ChargeQuotient extension passed at source `efd38cbe147185944f2ee059225ee414b6569be9`, using `--changed 55bc77544ec2d0e22f327e8c07747779175149b5`, in [run 51545558464](https://github.com/taco-jpg/p196-algorithm/actions/runs/51545558464), [job 159304713217](https://github.com/taco-jpg/p196-algorithm/actions/runs/51545558464/job/159304713217).

| Evidence cohort | Exact completed scope |
| --- | --- |
| Full corrected-scope verifier | 6,458 modules, 495 groups 和 10,974 endpoint entries; 6,458 matching accepted replay keys, zero fresh replays |
| Additive ChargeQuotient verifier | Whole-source rules for 6,459 modules; one selected module built/replayed 和 one group with four endpoints audited; one matching accepted replay key, zero fresh replays |
| Exact historical e891 union | 6,459 modules, 496 groups, 10,978 endpoint entries 和 6,657 bound mathematical inputs |
| Independent artifact collector | Exact ZIP/report/log/input bytes, source contracts 和 complete phase scopes revalidated; no Lean rerun |

**Both original overall jobs failed after the canonical verifier passed.** Their separate receipt binders compared allowed-axiom lists by order. This was a later evidence-binding failure; those job outcomes remain recorded as failed. The subsequent collector at `b9f5fcd5c048405c6911424a2156903131160504` completed successfully in [run 51547115599](https://github.com/taco-jpg/p196-algorithm/actions/runs/51547115599), [job 159309879444](https://github.com/taco-jpg/p196-algorithm/actions/runs/51547115599/job/159309879444). It validated the retained artifacts using exact allowed sets with duplicate rejection. It did not rerun Lean or rewrite the earlier job conclusions.

The [preserved e891 composition](audit/history/composed_active_e89197c.tar.gz) contains the exact receipt 和 complete input manifest binding this coverage to that historical snapshot. The [artifact recovery record](audit/active_ci_artifact_recovery.json) retains the original acceptance decision. The [full report archive](audit/history/active_ci_55bc775.tar.gz) 和 [original binder artifacts](audit/history/scope_binder_original_artifacts.tar.gz) preserve successful proof phases 和 failed outer-job provenance. The [corrected-scope extension report](../reports/research/W20ScalarT240ChargeQuotient/verification-corrected-scope.json) is distinct from the preserved [earlier upstream receipt](../reports/research/W20ScalarT240ChargeQuotient/verification.json).

The ScalarPairing correction changes registry scope prose, which is a fingerprinted proof-contract input. The full 55bc verification includes that correction. The scope-prose correction changes neither a theorem body nor the core verifier or its lexical helper. This evidence is a full baseline plus one checked extension; there was no single full execution of the final 6,459-module tree.

The [current research state](CURRENT_STATE.md) describes the theorem scopes independently of compilation. The complete accepted-cap W20 implication still requires an accepted cap. Earlier successful runs, historical computed controls, source-only checks 和 cached proof objects retain their exact scopes.

### Preserved verification stages

The retained full `7da82f8` gate covers 6,440 modules, 483 groups 和 10,868 endpoint entries. The following five additive cohorts selected 6/3/3/1/5 modules 和 36/18/8/1/43 endpoint entries respectively: joint-charge/frozen-domain additions, scalar suffix/paired domains, physical prefix/downstream cuts, phase mass, then assembly/scalar pairing. Their completed earlier composition at `4901050` covered 6,458 modules, 495 groups, 10,974 endpoint entries 和 6,655 mathematical inputs. These figures describe the contracts before the ScalarPairing prose correction.

The [full 7da record](audit/history/active_ci_7da82f8.tar.gz), [8acd composed history](audit/history/composed_active_8acd235.tar.gz) 和 [becb composed history](audit/history/composed_active_becb524.tar.gz) preserve their exact original reports. The [audit directory](audit/README.md) distinguishes current candidate status from retained historical evidence. Historical verification archives do not add mathematical source.

The separate [archive gate](ARCHIVE_VERIFICATION.md) must account for 31 packages, 34,867 archived modules 和 62 final endpoints. Eight receipt-confirmed packages cover 1,132 archived modules 和 16 final endpoints; complete archive acceptance remains pending.

## Historical active verification at 8acd235

The following preserved section describes the earlier 8acd235 snapshot. Its references to current counts or composed coverage belong to that historical source universe, not the publication candidate above.


The exact mathematical inputs at main commit
[`8acd235335dcbef1475cc3ecaa8909ad76d57525`](https://github.com/taco-jpg/p196-algorithm/commit/8acd235335dcbef1475cc3ecaa8909ad76d57525)
have **composed coverage from a complete baseline and four ordered checked extensions**.
Each original run retains its actual execution scope.

The [full baseline run 51513534482](https://github.com/taco-jpg/p196-algorithm/actions/runs/51513534482)
covers all 6,387 original modules at f022633. Every one of those sources remains
byte-identical. The [P8 extension run 51522459345](https://github.com/taco-jpg/p196-algorithm/actions/runs/51522459345),
[verification job 159229281074](https://github.com/taco-jpg/p196-algorithm/actions/runs/51522459345/job/159229281074),
passed at source `906458d586bf16d6b0717afaa9f8c3516a873377`, using
`--changed f0226331937874c910faa84d6bf48c4f426e94a3`.
The later 176aec receipt/catalog commit changes no mathematical input.

The [W20 extension run 51527141355](https://github.com/taco-jpg/p196-algorithm/actions/runs/51527141355),
[verification job 159244498729](https://github.com/taco-jpg/p196-algorithm/actions/runs/51527141355/job/159244498729),
passed at source `6fc94219c960aa020db5b655f49dc0790e2b6b50`, using
`--changed 176aec86de8fc458671e44bfc73cbb11d6b70888`.
Its subsequent 3fb3653 publication commit changes only documentation, catalog
and receipt paths. All four extensions completed on 23 December 2026 in America/Los_Angeles;
original machine timestamps remain UTC in their reports.

The [W20 triple run 51528693977](https://github.com/taco-jpg/p196-algorithm/actions/runs/51528693977),
[job 159249554050](https://github.com/taco-jpg/p196-algorithm/actions/runs/51528693977/job/159249554050),
checked source `cbd16ead7f1aaa024d5c66e379b2c1b4933a7006` against 3fb3653.
The next e90b4aa publication changes only documentation, catalog and receipts.
The [Layered run 51529498965](https://github.com/taco-jpg/p196-algorithm/actions/runs/51529498965),
[job 159252171257](https://github.com/taco-jpg/p196-algorithm/actions/runs/51529498965/job/159252171257),
checked source `16875a6e89fe1f0b92e3d6ca30607c5145bbc7cb` against e90b4aa.

The final checked Layered source and publication 8acd235 have divergent Git
history. Their entire `lean/` trees are nevertheless identical
(`339183166a348d7cdfb37cf09377d7aff1e4a7c9`), as are their entire `tools/`
trees (`3ddab0486da8f3d23a5df38dce47b349b88be699`). The receipt binds that
exact source equality without claiming a documentation-only descendant.

| Evidence cohort | Exact scope |
| --- | --- |
| Complete baseline | 6,387 original modules; all prior accepted replay keys matched |
| P8 extension | All 24 then-added modules and the unchanged original V3 bridge: 25 builds/replay checks, 24 matching prior keys, one fresh official replay |
| W20 extension | Seven additional modules, all freshly replayed; 26 endpoint entries |
| W20 triple extension | Two added modules; two accepted prior replay keys; six endpoint entries |
| Layered extension | Two added modules; two accepted prior replay keys; two endpoint entries |
| Current whole-tree rules | 6,422 modules and 475 registered groups passed |
| Unchanged contracts retained from baseline | 468 groups and 10,639 endpoint entries |
| Extension endpoint audits | 148 entries across P8ReturnReachability (68), P8SharpShield240 (11), V3FiniteReturnBridge (32), V3NumericalReturn (3), W20ScalarT240 (26), W20OuterTriple (6) and LayeredDomainCompleteness (2) |
| Combined active coverage | All 6,422 modules and 10,787 endpoint entries in 475 groups |
| Current input identity | 6,599 source, registry and Lake/toolchain inputs |

The [composed receipt](audit/lean_ci_verification.json) links the original full
report inside [active_ci_f022633.tar.gz](audit/history/active_ci_f022633.tar.gz)
and the exact [P8](../reports/research/P8ReturnReachability/verification.json),
[W20 scalar](../reports/research/W20ScalarT240/verification.json),
[W20 triple](../reports/research/W20OuterTriple/verification.json) and
[Layered](../reports/research/LayeredDomainCompleteness/verification.json) extension reports.
The [current input manifest](audit/lean_input_manifest.json) pins the combined
snapshot. No report is rewritten to claim a single full run over the larger
tree. Intermediate full reports remain preserved below.

Composition requires unchanged original sources, global registry/axiom policy,
pinned compiler and Lake inputs, active verifier and source helper. Every added
module needs build/replay coverage; every changed or new registry contract
needs an exact endpoint/axiom audit. The ordered reports must contain nested
source snapshots, and each intermediate contract must equal the current
contract restricted to the then-known groups. Each checked-source-to-next-base binding is pinned to its complete Git
comparison. The final report's source hashes cover the entire current tree.

The reusable [composition validator](../tools/check_composed_evidence.py)
rejects changed, missing or uncovered proof inputs and unsupported base-context
bindings. It validates existing evidence without running Lean.

```bash
python3 tools/check_composed_evidence.py
python3 tools/check_lean_evidence.py
```

The organization edits do not change mathematical sources, `tools/verify.py`
or `tools/lean_source.py`. Maintenance tests and reference/catalog checks
validate the separate indexing and evidence tooling.

The separate [archive run](https://github.com/taco-jpg/p196-algorithm/actions/runs/51513534539)
has not produced a complete accepted aggregate receipt. Active coverage does
not cover the 34,867 archived Lean sources. A complete archive claim requires
the 31-package aggregate described in [ARCHIVE_VERIFICATION.md](ARCHIVE_VERIFICATION.md).

## Earlier full gate for the corrected verifier

The [full gate at f022633](https://github.com/taco-jpg/p196-algorithm/actions/runs/51513534482)
passed for 6,387 modules, 469 groups and 10,671 endpoint entries. Its initial
`--changed` invocation switched to full verification because `tools/verify.py`
changed. All 6,387 prior replay keys matched; no fresh replay was required.
That run's organization job passed 100 maintenance tests, all 12 generated catalogs
and 8,916 local links. These counts describe that historical revision.

The exact earlier phase report, receipt and 6,558-input manifest are preserved
together in [active_ci_f022633.tar.gz](audit/history/active_ci_f022633.tar.gz),
with the archive digest recorded in the current receipt. The earlier scheduled
receipt and incomplete local attempts also remain preserved. The later research
additions are covered by the exact ordered extensions and composition checks above.

## Intermediate full gate after the first rec0 integration

[Run 51518040684](https://github.com/taco-jpg/p196-algorithm/actions/runs/51518040684)
verified all 6,392 modules and 10,708 endpoint entries from the `64afc424` main
snapshot at runner commit `a91e7be`. All 6,392 matching prior replay keys were
accepted; no fresh replay was required. Its exact phase report, receipt and
6,564-input manifest are preserved in
[active_ci_a91e7be.tar.gz](audit/history/active_ci_a91e7be.tar.gz).
The subsequent full gate at runner commit
[`5eb00f0992a164c868d457678687793ce801e683`](https://github.com/taco-jpg/p196-algorithm/commit/5eb00f0992a164c868d457678687793ce801e683),
[run 51520324012](https://github.com/taco-jpg/p196-algorithm/actions/runs/51520324012),
covered the e47c318 snapshot: 6,396 modules, 471 groups and 10,729 endpoint
entries, with six fresh official replays and 6,390 accepted prior keys. Its exact
report, receipt and 6,569-input manifest are preserved in
[active_ci_5eb00f0.tar.gz](audit/history/active_ci_5eb00f0.tar.gz). That full
run predates the T240/checker/charge additions; it is retained as historical
evidence, not relabelled as a run over the current source universe.

## Historical active verification at the original audit baseline

The active registered Lean source at commit
`83dc1c40f76e8377d287d416f95efc83adcfbbb8` has a successful full verification
receipt. The evidence is an existing scheduled CI run on **exactly the same Lean
source**, not a claim that every module was freshly rebuilt during the repository
organization session.

| Checked universe | Count |
| --- | ---: |
| Active Lean modules under `lean/P196/` | 6,387 |
| Registry project groups | 469 |
| Registered theorem endpoint entries audited | 10,671 |
| Distinct registered declaration names | 10,074 |
| Explicitly marked draft registry groups | 139 |
| Modules freshly kernel-replayed in the cited full run | 6 |
| Unchanged modules with previously accepted replay-ledger keys | 6,381 |

The [scheduled full run](https://github.com/taco-jpg/p196-algorithm/actions/runs/51393808827)
ran on 23 December 2026 at
`ea18ac1eb5d763ab991e3bfd3cfe5c13d308decc`. Its
[verification job](https://github.com/taco-jpg/p196-algorithm/actions/runs/51393808827/job/158795041951)
finished successfully. The log records repository rules passing, the complete Lake
build passing, kernel replay coverage of all 6,387 modules, all 10,671 registered
endpoints audited, and `ALL CHECKS PASSED` without a changed-only suffix.

This is the full scheduled workflow path. A green push job by itself is insufficient
evidence for a full rebuild: push jobs normally run only the changed closure.

## Why this receipt covers the audited revision

The [comparison from the full-run revision to the audited revision](https://github.com/taco-jpg/p196-algorithm/compare/ea18ac1eb5d763ab991e3bfd3cfe5c13d308decc...83dc1c40f76e8377d287d416f95efc83adcfbbb8)
contains 12 commits and 58 changed paths. None changes `lean/`, `tools/`, or
`.github/`. The corresponding Git subtree object IDs are identical at both
revisions:

| Directory | Identical Git tree object |
| --- | --- |
| `lean/` | `e9d0015ef49c5b65206dd16d1008d5da22687efe` |
| `tools/` | `051564fb18a3011a980ac61e2856bec6345b57fa` |
| `.github/` | `21f05f6c9c07a94fdf25abb46c1409db55241045` |

The `lean/` tree includes the sources, registry, Lake configuration and pinned
toolchain. The identical `tools/` tree includes the verifier. This establishes
source identity rather than relying on similar filenames, unchanged file counts,
or an unsupported label in a report.

These subtree IDs compare the two pinned historical revisions above. The
organizational changes add `lean/README.md`, so the final `lean/` directory tree
has a different object ID even though the compilable proof files are unchanged.
The publication check therefore preserves and compares the actual proof inputs:
`lean/P196/`, `lean/registry.json`, `lean/registry.d/`, `lean/lakefile.toml`,
`lean/lake-manifest.json`, and `lean/lean-toolchain`. Documentation and catalog additions
are not treated as changes to theorem source. The local receipt records this
scope explicitly; it does not claim that the final whole-directory tree is
unchanged. The additional verification-tool improvements described below are
tested separately; the historical CI receipt does not claim to have executed
those later tool revisions.

The [push check at the audited revision](https://github.com/taco-jpg/p196-algorithm/actions/runs/51493454617)
also passed, but correctly reports zero changed Lean modules and zero endpoints
requiring a new audit. It supplements the earlier full receipt; it is not described
as a new full verification.

The original organizational receipt, source identities, exact log excerpts, and
scope limitations remain in [verification_evidence.json](verification_evidence.json).
Its statements about an unchanged verifier describe that earlier organizational
revision. The [detailed CI receipt](audit/lean_ci_verification.json) retains that
run under its historical receipts; the [per-file mathematical input manifest](audit/lean_input_manifest.json)
pinned the then-current composed coverage in the preserved 8acd235 stage above. Current corrected-contract acceptance is tracked separately at the top of this document. The earlier 6,558-file
identity comparison remains historical evidence, rather than a claim that its
registry bytes still match after the documented metadata correction.

## Published organization commit: check completed

The organizational commit
[`6fb6ffa8b378fecffd07f5c43040991d804e7cc3`](https://github.com/taco-jpg/p196-algorithm/commit/6fb6ffa8b378fecffd07f5c43040991d804e7cc3)
was published successfully. Its
[push workflow](https://github.com/taco-jpg/p196-algorithm/actions/runs/51500180539)
and [verification job](https://github.com/taco-jpg/p196-algorithm/actions/runs/51500180539/job/159156613463)
both completed successfully. The continuation audit read the actual job log and
compared all the proof-input paths above, plus `tools/verify.py`, between
`83dc1c4` and `6fb6ffa`; none changed. Later verifier and shared lexical-helper
changes required separate tooling tests and a new full CI gate; both are now
covered by the successful `f022633` run recorded above.

| Check in that publication run | Observed outcome |
| --- | --- |
| Generated research catalog | 11 indexes, 13,401 paths, 469 registered groups, 6,387 active Lean modules and 41,954 archive members; passed |
| Local Markdown references | 1,748 Markdown files and 5,895 local links; zero errors |
| U44 alert-checker regression suite | Passed |
| Active Lean source rules | 6,387 files and 469 projects; passed |
| Changed-source build and endpoint audit | Empty closure: zero changed modules and zero endpoints; passed as **changed-only** |

The reference checker reported 173 external links without checking them over the
network. These figures describe that pinned run, not future repository contents.
For that `6fb6ffa` publication, the full Lean evidence was the earlier scheduled
run. The later corrected verifier has its own successful full receipt at
`f022633`. The interrupted local attempt remains recorded as interrupted;
successful publication does not rewrite its outcome.

## What the verifier establishes

[tools/verify.py](../tools/verify.py) checks registration, missing or byte-identical
Lean sources, forbidden proof shortcuts, compilation, kernel replay with
`lean4checker`, and the axioms of every selected registered endpoint. The permitted
axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The replay ledger is content keyed: the pinned toolchain, the compiled `.olean`,
and the Lake trace contribute to a module's key. An unchanged previously accepted
key can be reused. The historical scheduled run `51393808827` freshly replayed
six modules and reused 6,381 accepted keys. The later `f022633` full run reused
all 6,387 matching accepted keys; both audited 10,671 endpoint entries at their
respective revisions. The intermediate full run `51518040684` reused all 6,392 matching
accepted keys and audited 10,708 entries. The subsequent full run `51520324012`
reused 6,390 matching accepted keys, freshly replayed six modules and audited
10,729 endpoint entries at the e47 snapshot. The historical 8acd235 composed record combines
the unchanged f022633 baseline with four ordered extension runs. Their
respective selected-module/endpoint scopes are 25/114, 7/26, 2/6 和 2/2.
That historical coverage union contains all 6,422 modules 和 10,787 entries at its pinned snapshot.

Compilation and axiom checking do not constitute independent mathematical review
of a paper's interpretation of a theorem. A conditional theorem remains
conditional. A verified obstruction can rule out one mechanism without resolving
P196. See [CURRENT_STATE.md](CURRENT_STATE.md) for the research conclusions.
The 139 draft groups are explicitly unreviewed even though their sources pass the
same verification gates. Endpoint entries can repeat a declaration name, and
isolated draft modules can reuse namespaces. Neither registered endpoint entries
nor distinct declaration names count independently reviewed mathematical results.

## Reproduce the active checks

Requirements are Python 3 and the toolchain pinned in
[lean/lean-toolchain](../lean/lean-toolchain), currently Lean 4.19.0. The verifier
obtains `lean4checker` from the matching official tag when a checker has not already
been supplied. From the repository root:

```sh
python3 tools/verify.py
```

To save a report with separate rule, build, replay and endpoint outcomes:

```sh
python3 tools/verify.py --report-json /tmp/p196-verification.json
```

To confirm only that the current proof inputs still match the recorded successful
verification evidence, use `python3 tools/check_lean_evidence.py`. This compares every recorded
input's bytes, rejects new or missing inputs, and explicitly reports that Lean was
not run. A separate source-policy check is available as
`python3 tools/verify.py --rules-only --report-json /tmp/p196-source-rules.json`.
That mode does not compile, replay or audit endpoints and is labeled accordingly.
A later registry metadata correction can change byte identity without changing a
Lean declaration. Such differences must be retained explicitly and checked by the
normal current CI gate; the historical manifest remains pinned. Source-identity
comparison is a diagnostic, not a condition that prevents verifying a newer revision.

For a machine with limited RAM, explicitly control parallelism:

```sh
LEAN_NUM_THREADS=1 KERNEL_REPLAY_JOBS=1 python3 tools/verify.py
```

`KERNEL_REPLAY_BATCH_SIZE=1` starts a fresh checker process for each module,
releasing its imported environments before the next certificate. The default is
25 modules per process. `KERNEL_REPLAY_CHUNK_SIZE` remains a compatibility alias;
if both names are set, their positive integer values must agree. Invalid or
conflicting values fail before compilation and are recorded in the JSON report.

For a documentation-only change that leaves proof source, registry, verification
inputs and policy intact, compare with the unchanged upstream base:

```sh
python3 tools/verify.py --changed origin/main
```

This still checks repository-wide source rules. It builds changed modules and
their importers and audits affected registry entries. With no proof-input or
registry change, the build and endpoint closure are empty. Such a result must remain
labeled **changed-only**. A fresh full build was started during the organizational
audit, then stopped after the exact-source successful full CI receipt was found;
that interrupted attempt is not used as verification evidence.

The earlier local publication attempt completed the repository-wide rules check
(`6387 Lean files, 469 projects, OK`), then was interrupted during a period of
severe shared-host load before a complete changed-only result was available.
It is recorded as **interrupted**, not passed, in the JSON receipt. The subsequent
GitHub push workflow passed at `6fb6ffa`, as recorded above, and has been assessed
separately from this local attempt. The successful full CI receipt above covers
the unchanged proof inputs at that published revision.

The later tooling audit also completed every active source rule, then stopped its
fresh full build after workspace storage was exhausted. Its
[local report](audit/lean_verification.json) remains **incomplete**. It is not a
second full-build receipt. The successful CI result and byte identity provide
the active mathematical evidence; local interruption is recorded separately.

## Verification-tool improvements and their checks

The integrated verifier preserves the full build, kernel replay and exact endpoint
axiom gates. It adds atomic JSON reports, explicit source-only mode, progress
messages and faster comment/string scanning with the same source-policy rules.
Reports keep incomplete or failed stages visible instead of implying a full pass.

[Regression evidence](audit/verifier_regression.json) records actual Lean 4.19.0
fixtures for a valid proof, missing endpoint, forbidden axiom, compilation failure
and the source-only mode for the tool revisions identified in that historical receipt.
The merged verifier retains those checks and rejects known source-rule failures
before starting compilation. Source-identity rejection cases and lexical boundary
tests are separate software checks. These fixtures validate the changed tooling;
they do not establish a new P196 research result or substitute for a full run on
changed mathematical inputs.

A later Lean, registry, toolchain, or verifier change requires appropriate new
verification; this document is a pinned receipt, not a perpetual assertion about
future commits.

## Changes that require a full verification

The continuation audit found that the original `--changed` selector could skip
unchanged importers of a deleted or renamed module. It could also report an empty
successful check when only the toolchain, Lake configuration, dependency manifest,
verifier, its shared lexical helper, or registry-wide axiom policy changed. The selector now retains both
sides of renames and all deletions when following importers, and falls back to the
full check when a verification input or policy changes. An unreadable baseline
registry also requires the full check. Known source-rule failures stop before an
expensive build starts.

[test_verify_selection.py](../tools/test_verify_selection.py) runs regression
cases in isolated miniature Git repositories. They cover documentation-only
changes, transitive imports, removed and renamed modules, changed registry
fragments, changed verification inputs, axiom-policy changes, and early rejection
of forbidden source. The recording Lake fixture intentionally fails at the build
boundary; this suite checks **verification scope**, not mathematical compilation.

```sh
python3 tools/test_verify_selection.py
```

To inspect only registration, duplicate content and forbidden source constructs
in a prepared project, use `python3 tools/verify.py --rules-only`. This always scans
the entire active source set and stops before compilation, kernel replay or an
endpoint audit. Its success line is `SOURCE RULES PASSED`, never the full-gate
`ALL CHECKS PASSED`. A rules-only result is not evidence that a Lean file compiles.

Historical registry fragments are now read in one Git batch, and parsed sources
are reused for the import graph. These changes remove per-result Git subprocesses
and repeated source scans from a documentation-only check. The earlier scheduled
receipt predates this selector fix. The required full gate for the corrected
verifier passed at `f022633` in run `51513534482`, as recorded under
[Earlier full gate for the corrected verifier](#earlier-full-gate-for-the-corrected-verifier). Further verifier
changes still require appropriate new verification.

## Historical archives are a separate universe

The full active verifier does not build `.lean` files inside ZIP archives or old
Git tags. In particular, [calculation/math_v7.zip](../calculation/math_v7.zip)
contains 34,867 historical Lean source members. Its own README identifies them as
archive-only, outside main's registry and CI build. Its historical width-eight runs
report approximately 8.8–9.0 GB peak memory, above the repository's 8 GB per-file
contribution budget. They remain outside the current active verification claim.

Those historical sources and claims are preserved for provenance and separate
review. Their presence in an archive is neither a current successful build receipt
nor evidence that the sources are mathematically false. The archive's historical
axiom-grep command is not a substitute for the repository's complete endpoint and
kernel checks. Archive extraction must account for the leading `math_v7/` path
component before creating a separate build workspace.

The additional archive audit checked all 34,867 archived modules and the complete
16-module active dependency closure. The
[source-only archive report](audit/archived_source_rules.json) records no forbidden
constructs, exact duplicates, missing final roots or unresolved `P196` imports.
It explicitly records compilation, kernel replay and endpoint audits as **not
run**. Those source checks are useful evidence of an intact bundle, not a current
proof-verification receipt.

The [isolated archive guide](audit/ARCHIVED_LEAN.md) and
[archive runner](../tools/verify_archive.py) provide correct extraction, dependency
closure, all-module registration and the normal exact axiom audit. Reproduce the
in-memory source audit with:

```sh
python3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-rules.json
```

The [current archive guide](ARCHIVE_VERIFICATION.md) documents the canonical
runner and the separate [archive workflow](../.github/workflows/verify-archives.yml).
The workflow verifies every archived source plus its exact active dependency
closure; the active workflow verifies the complete active project separately.
The earlier expanded-project source preflight remains pinned historical evidence.
A full historical archive rebuild remains unverified until an actual successful
full-gate receipt is available; no memory-heavy module is silently counted as built.

See [ARCHIVE.md](../ARCHIVE.md) for the history boundaries and archive navigation.
