> **English reading copy.** This is a translated presentation of [the preserved source](MATHEMATICAL_NOTE.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Shared-carry restriction for the 000 final history

Let q0 be a complete symmetric decimal paired-coefficient row. Suppose its actual nongrowth successor q1 and q1's actual nongrowth successor q2 retain the same decimal width, with every coefficient of q2 at most9. For every adjacent position i,i+1, the pair (q0(i),q0(i+1)) satisfies the following necessary table.

| Class | Coefficients | Allowed successor classes |
|---|---|---|
| A | 0,1,4,5,6 | A,B,C,D,E |
| B | 2,7 | A,B |
| C | 9 | A,C,D,E |
| D | 10,11,14,15,16 | A,C,D |
| E | 12,17 | A,C |

The scalar alphabet excludes3,8,13,18. Inside its225 ordered pairs,169 satisfy the table and 56 are excluded. `compatible_pair_count` and `excluded_scalar_pair_count` prove those counts by kernel evaluation.

## Compact equivalent

`compatible_iff_constraints` proves that Compatible(x,y) is equivalent to ALL these conditions:

- x,y<19, with neither congruent to3 modulo5.
- x≥10 implies y is not congruent to2 modulo5.
- y≥10 implies x is not congruent to2 modulo5.
- x=9 implies y is neither2 nor7.
- y=9 implies x is neither2 nor7.

The first two forbidden rectangles have sizes28 and 28, intersect in4 pairs, and the9 versus2/7 condition adds4 pairs: 28+28−4+4=56. This is an explanation of the checked finite table, not a claim that every permitted word has a physical realization.

## Why shared carries matter

The unchanged original Local(s,p,q,x) has x as source coefficient and s as output coefficient. The first column uses Local(s,p0,p1,x) and Local(t,q0,q1,s), with t≤9. The next column uses Local(u,p1,p2,w) and Local(v,q1,q2,u), with v≤9. BOTH interior states p1,q1 are shared. Eliminating them separately would lose the extra56 exclusions. The finite certificate checks all original quotient guards, then combines exact incoming/outgoing label tables at the same interior product state.

`adjacent_local_compatible` establishes this statement directly from the original Local premises. `path_pair_adjacent` extends it through TWO original complete inverse Path witnesses with the same intermediate word. `actualFiber_pair_adjacent` uses the existing even mirrored-word ActualFiber semantics; its even scope is explicit.

## Complete physical words and actual196

actual_column_local constructs the original Local witness from the SAME full physical carry function at positions i,i+1,L−1−i,L−2−i. It includes odd widths and center positions. `two_nongrowth_profile_adjacent` supplies the complete-row consequence.

`canonical_three_nongrowth_small` transports a palindrome after three ordinary additions, under three actual zero terminal carries, to the required q2≤9 bound. `canonical_three_nongrowth_adjacent` then gives every adjacent earliest-row restriction. `actual196_three_nongrowth_adjacent` specializes it to the original orbit196 at arbitrary time t, with a palindrome at t+3. All three nongrowth hypotheses remain explicit. This strengthens the necessary 000-history branch condition; it does not eliminate that branch in every orbit state, prove first-hit minimality, or decide P196.

## Verification and continuation

Basic, Paths, Constraints, Words, Profiles, NineRuns and NineRunProfiles passed resource-bounded Lean4.19 compilation, SAME-object official replay, and imported endpoint audits. The source snapshots, compiled bodies, raw logs, commands and hashes are preserved in this checkpoint. Counts use no axioms. Other endpoints use only the permitted propext, Classical.choice and Quot.sound. The initial monolithic finite check exited137 without a theorem; its log is preserved.

The repository-wide changed-source gate and canonical catalog integration remain pending here. The neutral-nine-run extension is now also accepted locally: its exact18-endpoint manifest is neutral_run_manifest.json and its explanation is NEUTRAL_NINE_RESULTS.md. It contracts every positive-length9-run while preserving both endpoint carry states. In particular, the actual196 consumer excludes an earliest-row block12,9^k,0 or12,9^k,1 with k>0 if the same three nongrowth steps end at a palindrome. No unrestricted orbit-wide exclusion is claimed. P196 remains undecided.
