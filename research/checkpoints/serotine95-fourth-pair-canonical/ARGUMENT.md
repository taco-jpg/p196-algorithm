# Supplied canonical fourth-pair transport

Status: complete excluded Lean source 和 expanded imported type audit; author delta checks pass. Independent source review 和 native verification remain pending. The preserved weaker canonical source at 167ce7e96191c3373cc4fbf4f4d5d9bd2eb43ef2 is also pending, with no acceptance asserted.

## Exact statement

One n, one D : Nat → Nat → Nat, 和 one W : Nat → Nat supply all ten canonical rows of the SAME orbit. Premises retain the original width bound 3 ≤ W 0, nine actual full-width carries 010100100, seven heads [(7,4),(14,8),(5,13),(11,7),(2,9),(5,9),(11,9)], initial third in {9,17,18}, 和 the entire ninth folded row bounded by 9.

Write d = columnSum (D 0) (W 0) 3 和 u = columnSum (D 6) (W 6) 3. The conclusion is exactly:

| Initial d | Allowed SAME-row-six u |
| --- | --- |
| 2 or 6 | 4, 5, 9 |
| 4 or 8 | 9 |
| 9 | 4, 5, 6, 7, 9 |

This three-arm relation comprises thirteen necessary pairs. It does not assert realizability of every pair. In particular d ∈ {4,8} forces u=9, 和 u ∈ {6,7} forces d=9.

## Preserved transport

The source retains every original premise 和 all original transport code. Initial width four follows from original width three, canonical symmetry, head seven, 和 initial third support. DecimalWidthGrowth.width_lower_potential preserves the physical width bound. For each k : Fin 10, iterPairs_representation 和 canonical_columns_agree identify the physical width 和 finite folded columns with the SAME supplied D k, W k. carry_congr_upto transfers complete carries without assumptions on infinite tails. The exact Fin 9 clock, Fin 7 heads, 和 whole row-nine bound are transported as before.

The sole mathematical provider substitution invokes OuterElevenNineFourthPairPhysical.nine_step_fourth_pair_support with the same arguments. The existing he6 equality rewrites every sixth-row coefficient in the joint relation to columnSum (D 6) (W 6) 3. The initial coefficient is already definitionally columnSum (D 0) (W 0) 3.

## Exact delta 和 status

SOURCE_DELTA.json records ten occurrence-counted source replacements 和 three audit replacements. Applying them in order reconstructs the saved new bytes exactly. The 3474-byte transport span 和 177-byte sixth-row equality span remain byte-identical. SOURCE_ORIGINS.json records original source/audit identities, accepted public APIs, the new physical provider, 和 its separate source review.

The full imported audit repeats every hypothesis 和 the complete three-arm conclusion. It does not use an inferred-type alias. No new generator, inverse enumeration, candidate scan, native command, gate, registry, workflow, or branch update occurred. The separate candidate joint endpoint is not imported. This numeric canonical wrapper supplies no original196 or global first-palindrome claim.
