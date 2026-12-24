# Seven prefix exclusions, coefficient cuts, 和 actual low carries

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 206313a85d4767fc65b4a8ffddc606aaa9f228fc. P196 remains unresolved.

## Formal scope 和 files

This group has **6 modules / 29 public endpoints**, under `lean/P196/W20ScalarT240/`. Every cap consumer retains the original `capsB width rows = true` premise. Core proofs use width at least 5 or 4 as specified; the `_of_caps` consumers derive the required width from existing results.

| File | Principal public cap consumers | Endpoints |
| --- | --- | ---: |
| `SavedFiveCuts.lean` | `caps_phase49_bad_excluded`, `caps_phase50_bad_excluded`, their `_of_caps` wrappers | 8 |
| `SavedFiveThreeCuts.lean` | `caps_phase49_fourth_bounds`, `caps_phase52_three_bad_excluded`, its wrapper | 5 |
| `SavedFiveSpecial52.lean` | `caps_phase52_special_excluded`, its wrapper | 6 |
| `SavedFivePhase53.lean` | `caps_phase53_bad_excluded`, its wrapper | 4 |
| `SavedFiveValues.lean` | `caps_coefficient_exclusions`, `caps_coefficient_cutsB`, `caps_all_coefficient_cutsB` | 3 |
| `SavedFiveCarry.lean` | `caps_phase49_lowCarry_zero`, `caps_lowCarry_zero_at_phase49`, `caps_all_lowCarry_cutsB` | 3 |

Each namespace is `W20ScalarT240.PrefixWindow45` followed by its file stem.

## Exact exclusions 和 arguments

For each independent offset `b ∈ {0,80,160}`, the actual row prefixes exclude:

| Phase | Prefix length | Forbidden patterns |
| --- | ---: | --- |
| 49 | 3 | `[10,3,10]` |
| 50 | 3 | `[0,8,1]` |
| 52 | 3 | `[13,8,9]`, `[13,8,13]`, `[13,17,1]`, `[13,17,5]` |
| 53 | 2 | `[12,18]` |

The first two exclusions retain the actual fifth coefficient at moving phase 48. It bounds the shared phase-49 fourth coefficient; accepted subsequent edges contradict the forbidden continuation. The three-cut proof retains adjacent suffix carries through normalization, obtaining phase-49 fourth-coefficient bounds 12, 10, 和 11 before excluding the three corresponding phase-52 patterns.

The special phase-52 case has the unique retained predecessor chain `[10,6,4] → [0,13,9] → [6,4,4] → [13,8,9]`. The same phase-50 fourth coefficient would be at most 17 和 equal to 18. The phase-53 inverse uses the actual moving `take 3 → take 2` edge: output `[12,18]` forces source `[13,8,9]` 和 inward carry 1. These arguments preserve shared intermediate rows, actual suffix carries, 和 moving crops.

Existing Forward membership then gives five coefficient-value exclusions per lap: phase 49 index 2 excludes 10; phase 50 index 2 excludes 1; phase 52 index 2 excludes 1 和 5; phase 53 index 1 excludes 18. This is **15 value pairs across 12 X variables**, using `X[t][j] = 23*t+j`. There is **no unconditional phase-50 third-coefficient-5 exclusion**.

The carry consumer uses the actual `lowCarry t row 3 = (norm (row.take 3) (leftLow t (cut t))).2`. The retained phase-49 triples, after the `[10,3,10]` exclusion, normalize with zero exit for either binary inlet. Hence actual low carries at times 49, 129, 和 209 vanish. `LowAssignmentAgrees` binds these to `C[t][k] = 16560+24*t+k`: IDs **17739, 19659, 21579**.

## Finite accounting 和 limits

| Module | Finite input valuations |
| --- | ---: |
| Cuts | 376 |
| ThreeCuts | 546 |
| Special52 | 252 |
| Phase53 | 76 |
| Values | 107 |
| Carry | 26 |
| **Total** | **1383** |

These are finite valuations, not theorem counts or a complete five-cell census. The whole publication group is **10 modules / 40 endpoints**. Boolean consumers retain their assignment contracts; they do not certify CNF serialization, exporter correctness, or GAC. No cap witness or P196 decision follows.

Full arguments 和 source provenance remain in the [f549 checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/f5491f159cfafe07bedd44e046d52f7e4b4c6383/research/checkpoints/494839-w20-temporal-cuts), especially its `fifth`, `three`, `special`, `phase53`, `values`, 和 `carry` packages.

<!-- w20-window-reconciliation:start -->

## Canonical reconciliation

Verification: LEAN-VERIFIED for the registered endpoints of this group. The accepted source cohort is `206313a85d4767fc65b4a8ffddc606aaa9f228fc`; its receipt and source manifest remain unchanged. Canonical reconciliation source `2769d8645037f2d0a459ef804a2adb72b68ef66d` against main `679f0fd3b83168d6055bae55d3933a1ebafd38e7` passed 21 selected builds, 78 endpoint audits, and official replay or exact accepted-key reuse for all 21 modules. This is a selected-module reconciliation; P196 remains unresolved.

[Canonical receipt](research/W20WindowReconciliation/verification.json) · [Source manifest](research/W20WindowReconciliation/source_manifest.json) · [Accepted cohorts](research/W20WindowReconciliation/cohorts.json) · [Cache binding](research/W20WindowReconciliation/cache-binding.json)

<!-- w20-window-reconciliation:end -->
