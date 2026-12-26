# Exact actual196 parent-bit strengthening

Status: SOURCE_ONLY_NATIVE_PENDING. The paired Lean source has not been compiled, replayed, or imported by a native audit. This packet adds exactly two public endpoints in one Foundation-only module.

## Mathematical result

A positive-time canonical row of the original196 orbit, with width at least five, cannot have folded first four coefficients [10,13,6,0]. Consequently, if that SAME row has first four coefficients [10,4+9*u,6+9*v,9*w], with u/v/w bounded by one 和 w ≤ v, then u ≤ v.

The source imports only P196.Foundations.LychrelDigitSums. The generic one-step image exclusion is private. No R82 source is imported or edited.

## Nongrowing predecessor

For one actual admissible predecessor p of width L, write c_i = carry p i 和 h_i = carry p (L-i). These are actual cuts of p throughout. The zero final carry is h_0 = 0. The accepted reflected transition 和 nongrowing emission equations give:

| Column | Required new coefficient | Forced old coefficient | Lower inlet → outlet | Upper inlet → next cut |
|---|---:|---:|---|---|
| 0 | 10 | 5 | 0 → 0 | 0 → 0 |
| 1 | 13 | 6 | 0 → 0 | 0 → 1 |
| 2 | 6 | 13 | 0 → 1 | 1 → 0 |

Thus c_3 = 1 和 h_3 = 0. A new zero at column3 gives both old output digits zero by DecimalZeroGap.next_zero_no_overflow. DecimalZeroGap.simultaneous_zero_carries then gives c_4 = h_3 = 0. The accepted column equation at3 becomes 0 + 10*0 = p3 + 1, a contradiction. No high cut is chosen independently of the row.

## Growing predecessor

The exact outer overflow equation for required new outer10 is 10 + 10*c_1 = p0 + 1. Since p0 ≤ 18 和 c_1 ≤ 1, p0 = 9 和 c_1 = 0. The actual reflected equation with final carry1 gives h_1 = 1. The delayed reflected output at the next column is (9+1)%10 = 0. Therefore the new second coefficient is p1%10, at most9, contradicting13. No third or fourth assumption is needed in this branch.

## Actual196 attachment

The public exclusion assumes k > 0, Canonical (orbit 196 k) d W, W ≥ 5, 和 the four exact coefficients. In the successor-time case, canonical existence supplies the actual preceding row of orbit196. FoldedDecimal.representation_next supplies its actual next canonical digits. DecimalQuantitativeMass.decimalLength_of_canonical identifies the new width with W; nextWidth ≤ L+1 gives L ≥ 4. Accepted digit-value injectivity identifies the physical columns of the supplied d with that same transition. Infinite off-width tails are never equated.

The copied private same_canonical_columns helper is byte-identical to the accepted OneTenThree source pair 2e464caa2d0debe24d3801b88db904936a84ba54. Its accepted Foundation calls are reused; no accepted module is reexecuted.

## Exact R82 application

The inspected source blob b2801ba4938a44483750f231ac789c2c7dad72a7 is P196Research82.BWideCThreeFirstZeroZeroOneAncestry. Its late_supplied_ten_four_four_twelve_ancestry retains an ordinary arm with:
- the SAME a canonical at orbit 196 (t-17), width W-1;
- t ≥ 110; accepted original196 width bounds give W ≥ 27 for that supplied canonical row;
- folded prefix [10,4+9*u,6+9*v,9*w];
- u/v/w/H ≤ 1, w ≤ v, 和 w = 1 → H = 1;
- all predecessor/successor digit, carry, width, 和 transition witnesses.

Apply actual196_affine_parent_bits_order with k = t-17, d = a, current width = W-1. The existing time bound gives positive time. Applying the accepted numeric196_width_bounds to the SAME canonical row at t-17, with canonical width uniqueness, gives current width at least26, hence at least5. This invokes an existing theorem; it is not a new width hypothesis. Reading the four existing prefix entries supplies the four coefficient hypotheses. No new time, width, growth, or independent carry condition is introduced. The other R82 branch 和 every existing witness remain retained; the new conclusion is conjoined only to this ordinary arm.

If u ≤ v failed, the retained bounds force u=1, v=0, w=0, giving the forbidden exact prefix. The H condition is not needed for this implication. The complete first-hit frontier or the whole original196 problem is not claimed resolved.

## Verification performed here

The complete paired source 和 full two-endpoint audit were read back byte-for-byte. The source has one import, eight private theorems, two public theorems, 和 exactly two fully qualified axiom queries. Both complete trimmed public types match the audit examples literally. Small scalar diagnostics inspected 196 assignments for the four new private implications, with four satisfying assignments 和 zero counterexamples. Those diagnostics are not Lean acceptance.

Native compilation, official same-object replay, 和 full imported audits remain root-owned. No remote branch/ref mutation, native call, original workflow log request, or artifact acquisition occurred.
