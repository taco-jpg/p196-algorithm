# Seven prefix exclusions, coefficient cuts, and actual low carries

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 206313a85d4767fc65b4a8ffddc606aaa9f228fc. P196 remains unresolved.

## Formal scope and files

This group has **6 modules / 29 public endpoints**, under `lean/P196/ScalarCapChecks240/`. Every cap consumer retains the original `capsB width rows = true` premise. Core proofs use width at least 5 or 4 as specified; the `_of_caps` consumers derive the required width from existing results.

| File | Principal public cap consumers | Endpoints |
| --- | --- | ---: |
| `SavedFiveCuts.lean` | `caps_phase49_bad_excluded`, `caps_phase50_bad_excluded`, their `_of_caps` wrappers | 8 |
| `SavedFiveThreeCuts.lean` | `caps_phase49_fourth_bounds`, `caps_phase52_three_bad_excluded`, its wrapper | 5 |
| `SavedFiveSpecial52.lean` | `caps_phase52_special_excluded`, its wrapper | 6 |
| `SavedFivePhase53.lean` | `caps_phase53_bad_excluded`, its wrapper | 4 |
| `SavedFiveValues.lean` | `caps_coefficient_exclusions`, `caps_coefficient_cutsB`, `caps_all_coefficient_cutsB` | 3 |
| `SavedFiveCarry.lean` | `caps_phase49_lowCarry_zero`, `caps_lowCarry_zero_at_phase49`, `caps_all_lowCarry_cutsB` | 3 |

Each namespace is `W20ScalarT240.PrefixWindow45` followed by its file stem.

## Exact exclusions and arguments

For each independent offset `b ∈ {0,80,160}`, the actual row prefixes exclude:

| Phase | Prefix length | Forbidden patterns |
| --- | ---: | --- |
| 49 | 3 | `[10,3,10]` |
| 50 | 3 | `[0,8,1]` |
| 52 | 3 | `[13,8,9]`, `[13,8,13]`, `[13,17,1]`, `[13,17,5]` |
| 53 | 2 | `[12,18]` |

The first two exclusions retain the actual fifth coefficient at moving phase 48. It bounds the shared phase-49 fourth coefficient; accepted subsequent edges contradict the forbidden continuation. The three-cut proof retains adjacent suffix carries through normalization, obtaining phase-49 fourth-coefficient bounds 12, 10, and 11 before excluding the three corresponding phase-52 patterns.

The special phase-52 case has the unique retained predecessor chain `[10,6,4] → [0,13,9] → [6,4,4] → [13,8,9]`. The same phase-50 fourth coefficient would be at most 17 and equal to 18. The phase-53 inverse uses the actual moving `take 3 → take 2` edge: output `[12,18]` forces source `[13,8,9]` and inward carry 1. These arguments preserve shared intermediate rows, actual suffix carries, and moving crops.

Existing Forward membership then gives five coefficient-value exclusions per lap: phase 49 index 2 excludes 10; phase 50 index 2 excludes 1; phase 52 index 2 excludes 1 and 5; phase 53 index 1 excludes 18. This is **15 value pairs across 12 X variables**, using `X[t][j] = 23*t+j`. There is **no unconditional phase-50 third-coefficient-5 exclusion**.

The carry consumer uses the actual `lowCarry t row 3 = (norm (row.take 3) (leftLow t (cut t))).2`. The retained phase-49 triples, after the `[10,3,10]` exclusion, normalize with zero exit for either binary inlet. Hence actual low carries at times 49, 129, and 209 vanish. `LowAssignmentAgrees` binds these to `C[t][k] = 16560+24*t+k`: IDs **17739, 19659, 21579**.

## Finite accounting and limits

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

Full arguments and source provenance remain in the [f549 checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/f5491f159cfafe07bedd44e046d52f7e4b4c6383/research/checkpoints/494839-w20-temporal-cuts), especially its `fifth`, `three`, `special`, `phase53`, `values`, and `carry` packages.

<!-- w20-predecessor-integration:start -->

## Canonical predecessor integration

Verification: source `a7842ebfc74bd383b390c66d07fd2092c1526cfc` against main `f53d96cfc8711d27bf2c3088667bcd0af26a66ed` passed the unchanged canonical gate for 50 selected modules, 19 groups and 133 endpoints. 40 modules reused exact previously accepted object keys; 10 received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Source manifest](../../research/W20PredecessorIntegration/source_manifest.json) · [Actual cache binding](../../research/W20PredecessorIntegration/cache-binding.json)

<!-- w20-predecessor-integration:end -->

<!-- accepted50-publication:start -->

## Original accepted50 evidence and metadata recovery

The original source a7842ebfc74bd383b390c66d07fd2092c1526cfc passed the unchanged canonical mathematical gate for 50 modules, 19 groups, and 133 endpoints, with 40 prior accepted-key reuses and 10 first official replays. Its resource gate also passed. Original run 51635424665 remains a whole-run failure because the later Ports checkpoint report-path audit failed. This separate publication-only maintenance is passed. No Lean compilation, kernel replay, or verifier run is repeated here.

The report's canonical integration text was regenerated with the exact original report formatter and authenticated raw receipts, because the original artifact did not include the generated Markdown reports. All original proof, resource, archive, and serialized-ledger bytes are preserved separately. The full87 closure keeps its original pre-acceptance partial-artifact label. No cap witness or P196 resolution is asserted.

[Original canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Original resources](../../research/W20PredecessorIntegration/resource-monitor.json) · [Publication recovery](../../research/W20Accepted50Publication/publication.json)

<!-- accepted50-publication:end -->
