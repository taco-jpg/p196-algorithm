# Actual N152 carry coordinates

## Status and scope

This package connects the existing physical moving-cut restrictions to the original numerical column convention. The carry values are actual original-junction normalization outputs. Source seams retain modulo152 indices; background pieces and trims retain their original absolute phase.

The intended hypotheses are `N152Audit.Width18 Q` and acceptance of every original `edge152 Q t` for `t < 152`. No seam existence, independent carry choice, numerical solver premise, equality between `Q 76` and `Q 0`, or decision about196 is asserted.

All six modules and 39 registered endpoints have passed bounded Lean compilation and fresh official kernel replay. The package contains62 fixed readings and 20 high triple domains. The four-module54-row prefix remains unchanged; two new modules add the eight separately proved even successor carries. Public import-only relocation passed the repository gate recorded below.

## Exact coordinate bridge

Write `L(t) = 22 + floor(20t/152)` and `R(t) = L(t) + 18`. For `0 <= t < 152`, the physical readings use the genuine `edge152 Q t` source:

```lean
lowAt Q t c := N76PhysicalBridge.lowCarry (edge152 Q t) (c - 22)
highAt Q t c := N76PhysicalBridge.highCarry (edge152 Q t) (c - 22)
```

`low_at_right` proves `lowAt Q t (R t) = (seamLow t (Q t)).2` from the actual width. `high_at_offset` proves the high reading at `L(t)+k` is the reverse normalization of `(Q t).drop k`, entered through the already-proved actual high inlet. Thus `k=0` is the whole seam high exit, and `k=1` is the carry entering the first coefficient from the reversed remainder. `coefficient_at_left` identifies the coefficient at `L(t)` with the actual source head.

The low identity cuts the original source at the full left-padding-plus-seam length. The high identity uses `actual_high_port` with the bound extracted from original checker acceptance; it never substitutes a free carry. The finite-window physical bridge definitions are reused as published.

## Second lap and true return

`columns_shift76` proves both numerical cuts move by10 under a76-phase shift. A second-lap row uses its actual phase and the shifted column, while checker transport preserves the same source and target words.

At the final odd moving cut, the real edges are151: `Q151 -> Q0` and 152: `Q0 -> Q1`. The latter is supplied by the previously proved first152-to-all456 lift. The subsequent normalization is transported to phase0 before assigning a model name. Consequently the two final low rows are `a_151_59 = 0` and `a_0_40 = 0`; no variable for numerical phase152 is invented.

## Fixed high carries

The existing exact physical triple theorem constrains `(coefficientAt L, highAt (L+1), highAt L)` at all20 moving cuts across both laps. The first coordinate is a raw pair coefficient in0..18, not a decimal digit. Projecting only the singleton carry coordinates gives the following30 named readings.

| Name | Value | Original variable index |
|---|---:|---:|
| `b_7_22` | 0 | 3734 |
| `b_7_23` | 1 | 3735 |
| `b_15_23` | 1 | 4776 |
| `b_15_24` | 1 | 4777 |
| `b_37_26` | 0 | 7642 |
| `b_37_27` | 0 | 7643 |
| `b_45_27` | 0 | 8684 |
| `b_45_28` | 0 | 8685 |
| `b_53_28` | 0 | 9726 |
| `b_53_29` | 0 | 9727 |
| `b_60_29` | 0 | 10638 |
| `b_60_30` | 0 | 10639 |
| `b_68_30` | 0 | 11680 |
| `b_75_31` | 0 | 12592 |
| `b_75_32` | 0 | 12593 |
| `b_83_32` | 0 | 13634 |
| `b_83_33` | 1 | 13635 |
| `b_91_33` | 1 | 14676 |
| `b_91_34` | 1 | 14677 |
| `b_113_36` | 0 | 17542 |
| `b_113_37` | 0 | 17543 |
| `b_121_37` | 0 | 18584 |
| `b_121_38` | 0 | 18585 |
| `b_129_38` | 0 | 19626 |
| `b_129_39` | 0 | 19627 |
| `b_136_39` | 0 | 20537 |
| `b_136_40` | 0 | 20538 |
| `b_144_40` | 0 | 21579 |
| `b_151_41` | 0 | 22491 |
| `b_151_42` | 0 | 22492 |

The non-singleton phase22/30 domains and their second-lap translates remain as full triple domains; they are not replaced by guessed carry pins. Phase68 has a fixed whole-source high exit but a free binary inward coordinate in its allowed table.

## Odd-window low carries

The existing physical two-window theorem gives these24 readings. Values follow from both genuine consecutive original edges and are then expressed at their actual right cuts.

| Name | Value | Original variable index |
|---|---:|---:|
| `a_7_40` | 0 | 3686 |
| `a_8_41` | 1 | 3817 |
| `a_15_41` | 0 | 4728 |
| `a_16_42` | 1 | 4859 |
| `a_37_44` | 0 | 7594 |
| `a_38_45` | 0 | 7725 |
| `a_45_45` | 0 | 8636 |
| `a_46_46` | 1 | 8767 |
| `a_53_46` | 0 | 9678 |
| `a_54_47` | 1 | 9809 |
| `a_75_49` | 0 | 12544 |
| `a_76_50` | 0 | 12675 |
| `a_83_50` | 0 | 13586 |
| `a_84_51` | 1 | 13717 |
| `a_91_51` | 0 | 14628 |
| `a_92_52` | 1 | 14759 |
| `a_113_54` | 0 | 17494 |
| `a_114_55` | 0 | 17625 |
| `a_121_55` | 0 | 18536 |
| `a_122_56` | 1 | 18667 |
| `a_129_56` | 0 | 19578 |
| `a_130_57` | 1 | 19709 |
| `a_151_59` | 0 | 22443 |
| `a_0_40` | 0 | 2775 |

## Even-window successor low carries

The parent result `N152EvenTails.first152_even_low_exits` already proves the actual normalized exit at both genuine laps. `EvenLowCarries` only composes that result with `low_at_right` and proves the eight literal coordinate rows. The parent terminal/transport proof is not repeated.

| Name | Value | Original variable index |
|---|---:|---:|
| `a_23_43` | 0 | 5771 |
| `a_31_44` | 0 | 6813 |
| `a_61_48` | 0 | 10721 |
| `a_69_49` | 0 | 11763 |
| `a_99_53` | 0 | 15671 |
| `a_107_54` | 0 | 16713 |
| `a_137_58` | 0 | 20621 |
| `a_145_59` | 0 | 21663 |

`ExtendedNamedCarries` appends these eight names to the frozen54-name prefix. It reuses the prefix name and physical-reading theorems, then proves the combined62 names are distinct and their coordinates/value ranges valid.

## Attribution and numerical scope

The moving-cut scalar arithmetic belongs to the recovered private three-module artifact, whose actual-checker integration is published as `N76MovingCutPorts`. This package adds the actual coordinate bridge and its two-lap named export. It reuses original normalization, `localEdge_shift76_variable`, the N152456-edge lift, and existing `N76PhysicalBridge` carry definitions. It does not rederive the scalar projection tables or the width4 census.

The literal numerical names and indices are checked read-only against the frozen original names and their unchanged enriched prefix. The name-generation expression is also tied to a literal table in Lean. This supplies exact coordinates for physical carry readings; it does not prove that every arbitrary numerical solver valuation equals those readings, nor does it claim a general numerical-model equivalence.

No numerical input is changed and no query is launched by this package. The previously frozen64-row instance remains separate.

## Verification

Compiler: Lean4.19.0. Replay: official `lean4checker` at commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`. Each invocation uses one pinned CPU,8GiB address-space, and 1200-second CPU/wall limits. Source-matched receipts and all failed attempts are retained. Public import-only relocation preserves every non-import source byte.

The six frozen source modules are `CarryCoordinates`, `HighCarries`, `OddLowCarries`, `NamedCarries`, `EvenLowCarries`, and `ExtendedNamedCarries`. Their39 printed endpoints use only the standard `propext`, `Classical.choice`, and `Quot.sound` axioms; the direct `decide +kernel` table/name checks are axiom-free, while the combined62-name export equality uses `propext`.

Successful private compilation and replay of the six new modules consumed17.454281 CPU-seconds in total; maximum observed peak RSS was667748KiB. Every invocation kept the stated resource bounds.

Four failed compile attempts are retained: one list-association rewrite in the high-coordinate bridge, one Boolean theorem spelling in the fixed-high projection, and two list-membership simplifier spellings in the odd-row export. The substantive coordinate, triple, and two-window statements were not weakened. The final name certificate compiled on its first attempt.

The exact proof and mapping receipts are `verification_62.json` and `carry_rows_62.json` in the private archive. These bind every source, successful compiler/replay log, original model metadata, original names, and unchanged enriched name prefix.

For private import coherence, the already verified parent source `N152EvenTailsActual.lean` was copied as `N152EvenTailsForCarry.lean` with only its `PhysicalEven` import redirected to the private dependency. Its proof bodies and namespace are byte-identical outside imports. That compatibility copy was compiled and officially replayed, is fully attributed, and is excluded from the six new public modules. Public `EvenLowCarries` imports `P196.Boundaries.Seam152.EvenTails.N152EvenTails` directly. The original source hash, import-only diff, and receipts are pinned separately.

## Public repository gate

Independent source, export, scope and final-candidate reviews passed. The unchanged gate `python3 tools/verify.py --changed 3075daa960ed56be498d38568d96437a41b9d8d3` completed **ALL CHECKS PASSED**: six builds, six fresh official independent kernel replays, and 39 permitted-axiom audits. It used61.287s wall,59.102s CPU, and 669852KiB peak child RSS on one CPU with an8GiB limit. The separately published EvenTails parent is commit3075daa960ed56be498d38568d96437a41b9d8d3.
