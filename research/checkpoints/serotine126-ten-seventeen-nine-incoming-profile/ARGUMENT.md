# TenSeventeenNine: SAME incoming history

## Public scope

The full2 candidate starts from the supplied canonical representation of `orbit 196 k`, width `W≥4`, 和 folded prefix `[10,17,9]`. The first endpoint requires positive time. It returns `W≥6` 和 the SAME nongrowing predecessor at `k−1`, width exactly W, prefix `[5,8,9+5b]`, bit b, lower cuts `000b`, reflected cuts `0011`, canonicality, admissibility, exact nextWidth, 和 the complete column join.

The second endpoint requires `k≥3`. It retains that SAME predecessor, selects b=0, 和 returns its SAME growing predecessor at `k−2`, width exactly `W−1`, prefix `[14,3+9a,6+9c]`, lower cuts `01ac`, reflected cuts `1ach`. The three remaining parameters a,c,h are bounded bits. No additional relation among them is asserted.

## First incoming edge

An overflowing predecessor with emitted outer10 has old outer9, lower first carry0, 和 reflected first carry1, by the literal growing-head helper. Its delayed contribution to the second output is zero, so that output is at most9. This excludes second17.

For the nongrowing clock, exact actual cells give old outer5, second8, low cuts00, 和 reflected cuts01. The third cell `NgCell x 0 1 9 b e` gives `x=9+5b,e=1`. Both x9/low0 和 x14/low1 remain.

At width4 the target second17 reflects to third9. At width5 its third coefficient9 is a central digit sum, which must be even. These two contradictions give the necessary width bound6; no minimal realizable width is claimed.

## Excluding a second nongrowing edge

Suppose the SAME [5,8,9+5b] row had a nongrowing actual predecessor. The necessary next row is

| Time | Prefix | Lower cuts | Reflected cuts |
|---|---|---|---|
| k−2 | [2,14,4+2b+5c] | 001c | 010b |
| k−3 | [1,7,2+b+2c] | 0000 | 000c |

Here b,c are bits 和 b+c≤1. The first row retains the x9 corner through c=1. The next edge cannot grow: the existing small-head bound makes a growing outer2 output's second coefficient at most11, contradicting14. The second row therefore has the displayed SAME nongrowing origin 和 unchanged width.

Accepted `Actual196OuterOneGlobal.actual196_outer_one_tail` is applied to that exact last canonical row. Its positive-second conjunct gives `7≤4+b+2c`, while b+c≤1 makes the right side at most6. The original guard k≥3 supplies the positive-time predecessor requests; the final Global application is valid even at time0.

## Remaining growing edge

The [5,8,9+5b] row consequently has a growing predecessor. Its outer coefficient is14. Writing its actual first reflected carry as a, second8 forces `p1=3+9a` 和 lower carry2=a. The third equation excludes b=1 和 forces `p2=6+9c`, with c the SAME reflected second carry 和 lower third carry. The reflected third bit h stays explicit.

A preliminary handwritten formula `[14,3+8a,6+a+9c]` was rejected before any source publication: a=1 requires second12, not11. `PRELIMINARY_CORRECTION.json` preserves this correction 和 a concrete satisfying counterexample. The paired source contains only the corrected formula.

## Reuse, status, 和 limits

Twenty-one complete helper declarations are literal credited spans from prior source packets. The corrected FourSeventeen x9 theorem is used; its historical false zero-carry conclusion stays explicitly rejected. One following declaration's documentation comment is omitted from a copied span; no theorem/proof token changes. The public Global theorem is imported directly. Its original Foundation/OuterOne/Global dependency closure is recorded without acquiring or replaying objects.

Four new scalar implications were checked once over532 assignments, with14 satisfying antecedents 和 zero failures. The separate source/API checker records63 passes, zero failures. Existing scalar diagnostics were not rerun. R134 supplied an independent symbolic check of the corrected chain; that assistance is not a genuine source review or native acceptance.

This is a necessary history refinement, not an occurrence claim, a whole-family exclusion, a first-palindrome claim, or a solution of original196. New source/native acceptance remain pending. The fixed native cohort is unchanged.
