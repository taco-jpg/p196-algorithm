# Accepted13 integration handoff

**13 accepted Lean modules; 18 distinct audited endpoints; three original acceptance cohorts.**

This handoff reuses exact accepted sources, compiled objects, controls, expanded audits, 和 permanent receipts. It makes no current-main integration claim. P196 remains unresolved.

## Separate original32 dependency

The original32 handoff remains separate at checkpoint `9d7e6bfadf9ee6de1144b777e96a6972d484ba0c`, with its unchanged proposal at `research/checkpoints/serotine8-nongrowth-20261224/accepted32_integration_proposal/owned_leaf_proposal.json`. Its 32 modules / 72 endpoint audits are excluded from this new 13 / 18 count. Its historical pending0110 wording is preserved as original history.

## Original acceptance cohorts

| Cohort | Modules / endpoints | Original source | Permanent proof receipt | Cache Git blob |
|---|---:|---|---|---|
| original0110 | 4 / 5 | `23570d84b6093edc5b02efbd62f43db56752afcc` | `1d6a3bb6c60f647acb370be7ec09d8793e653788` | `bb0bff1df95b554acf954a84ab94cfbdf3c7251c` |
| incoming1110_guards | 5 / 7 | `2419c4bcb4dabaff5607f40c953f1839aeef39d0` | `f317a3b923687cdd387ce9b8178ea5de933eaf86` | `e0218727d2cedf7ae508866b602f42292e9e3f5b` |
| complete_original1110 | 4 / 6 | `8f5f0c315dba1027c583ba2cec0045900be6955a` | `8dd9619bff4f26bb273cb1f21f0467f6acc1c51a` | `e1c1ee1e3ecd946caeafb5eb408a66078195b52f` |

The original cohorts contain 13 strict compiles, 13 official same-object replays, 和 three expanded imported audits. This metadata task ran zero native proof processes.

## Exact module roster

All logical modules use the prefix `P196.Direct196Nongrowth.` 和 map to `lean/P196/Direct196Nongrowth/<name>.lean`. The JSON records original source commit/path, source bytes/SHA256/Git blob, ordered imports, object bytes/SHA256, complete endpoint names, observed axioms, proof receipt, 和 durable cache Git blob.

| Module | Source bytes | Audited endpoint names |
|---|---:|---|
| `OriginalNongrowthNineRuns` | 11448 | `Direct196Nongrowth.original_nongrowth_nine_run_iff` |
| `Original0110Grammar` | 8301 | `Direct196Nongrowth.nongrowth_then_original110_iff_original0110` |
| `Original0110Canonical` | 3673 | `Direct196Nongrowth.canonical_nongrowth_two_overflows_fourth_palindrome_iff_original`; `Direct196Nongrowth.actual196_nongrowth_two_overflows_fourth_palindrome_iff_original` |
| `Original0110ModularControl` | 1978 | `Direct196Nongrowth.original0110_modular_first_hit_control` |
| `Incoming1110LowRuns` | 7906 | `Direct196Nongrowth.incoming1110_zero_left_boundary`; `Direct196Nongrowth.incoming1110_low_nine_length` |
| `Incoming1110MixedRuns` | 3257 | `Direct196Nongrowth.incoming1110_mixed_nine_run_guard` |
| `Incoming1110LowDouble` | 8575 | `Direct196Nongrowth.incoming1110_low_double_guard` |
| `Incoming1110RunGuard` | 2993 | `Direct196Nongrowth.Research1110.incoming1110_run_guard` |
| `Incoming1110Canonical` | 4151 | `Direct196Nongrowth.Research1110.canonical_three_overflows_fourth_palindrome_run_constraints`; `Direct196Nongrowth.Research1110.actual196_three_overflows_fourth_palindrome_run_constraints` |
| `OriginalOverflowNineRuns` | 6167 | `Direct196Nongrowth.original_overflow_emission_iff`; `Direct196Nongrowth.original_overflow_nine_run_iff` |
| `Original1110Grammar` | 8429 | `Direct196Nongrowth.overflow_then_original110_iff_original1110` |
| `Original1110Canonical` | 3517 | `Direct196Nongrowth.canonical_three_overflows_fourth_palindrome_iff_original`; `Direct196Nongrowth.actual196_three_overflows_fourth_palindrome_iff_original` |
| `OriginalFourStepLanguages` | 2912 | `Direct196Nongrowth.actual196_four_step_growth_tail_source_languages` |

## Dependency graph

The source graph contains 11 internal import edges. The sole direct cross-cohort edge is `OriginalFourStepLanguages` → `Original0110Canonical`. Its original0110 transitive chain continues through `Original0110Grammar` → `OriginalNongrowthNineRuns`. These are exact source imports; the finite `Original0110ModularControl` is a separate accepted leaf.

| Consumer | Imported cohort modules |
|---|---|
| `Original0110Grammar` | `OriginalNongrowthNineRuns` |
| `Original0110Canonical` | `Original0110Grammar` |
| `Incoming1110LowDouble` | `Incoming1110LowRuns` |
| `Incoming1110RunGuard` | `Incoming1110LowRuns`, `Incoming1110MixedRuns` |
| `Incoming1110Canonical` | `Incoming1110RunGuard`, `Incoming1110LowDouble` |
| `Original1110Grammar` | `OriginalOverflowNineRuns` |
| `Original1110Canonical` | `Original1110Grammar` |
| `OriginalFourStepLanguages` | `Original0110Canonical`, `Original1110Canonical` |

There are 15 boundary import edges to eight accepted direct dependencies. Four belong to the separate original32 owned-source handoff; the remaining four retain their original import-cache or standalone acceptance provenance.

| External module | Existing provenance |
|---|---|
| `P196.Agent104P620Witness.ActualPrefix` | `original_full92_acceptance_originalA6_carrier` |
| `P196.Agent2SaturatedProfile.TemplateStep` | `accepted32_original_import_cache` |
| `P196.Direct196Nongrowth.OriginalNongrowthEmission` | `separate_accepted32_handoff` |
| `P196.Direct196Nongrowth.OriginalSourceCanonical` | `separate_accepted32_handoff` |
| `P196.Direct196Nongrowth.OriginalSourceGrammar` | `separate_accepted32_handoff` |
| `P196.Direct196Nongrowth.SourceNineContacts` | `separate_accepted32_handoff` |
| `P196.Foundations.LychrelDigitSums` | `accepted32_original_import_cache` |
| `P196.N152CarrySeparation.NeutralRunInverse` | `original73_standalone` |

## Exact reuse boundaries

The 13 objects were accepted through the original strict standalone compiler, official same-object checker, 和 full intended-type/axiom audits. Their Lake traces are absent. The JSON retains `trace_present: false`, null trace hashes, 和 null canonical Lake object/trace keys, together with the actual original standalone receipts.

Original source bytes 和 receipt bytes were not rewritten. No main, registry, verifier, workflow, or ref was mutated. No second integration writer was started. This handoff supplies source/receipt bindings to the designated integration owners; it does not claim a fresh-main gate outcome.

The complete source-language classification is conditional on the stated canonical row, actual later carries, 和 fourth-output palindrome. The necessary-guard cohort remains distinct from the complete original1110 equivalence. The finite control does not establish actual196 entry.
