# Protected mixed-stock temporal drift

**Status: arithmetic paper proof; finite executable controls, not a Lean/kernel receipt.** No proof of literal 196 nonpalindromicity or of original `no_finite_dfa_196`. No changes to the original arithmetic/checker. The supplied MixedStockWeight, MaximumProtectedRaw, and LiteralSaturatedLowShape commit IDs returned 422, and the corresponding files could not be located on accessible main. The cutoff extraction and charged-weight statement below are used only in the explicit form in the handoff. Original accessible source: [Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean). Independently rederive the pure18 inverse gate of the [island paper](../saturated-central-island-genealogy/README.md).

## The exact rank theorem (no nine-ordinal identification)

Take any genuine chronological interval [s,s+H] of actual reverse-add, ordinary LowCount<=K at every clock, and a common pair of integer cutoffs D>=max(C+4,K+3,4). At each clock exactly r maximal ordinary raw9/raw18 runs have length >=D; every remaining maximal raw9/raw18 run has length <=C. This is the explicit maximal-total-stock plateau hypothesis; no cofinal Bad, constant low count, fixed phase signs, or bound on other run types.

A_t = number of protected ordinary raw18 runs; N_t=r-A_t; M_t = number of protected raw9 runs with matched00 wires. Then on every true step of this rectangle,

    A_(t+1) = A_t + M_t
    N_(t+1) = N_t - M_t
    sum_{s<=t<s+H} M_t = A_(s+H)-A_s <= r-A_s.

This is a bijection for high-run ancestry, NOT an assumed bijection for the nine runs.

**Proof.** For width L, full symmetric raw array p_i=x_i+x_(L-1-i), exact carries k_0=0, k_(i+1)=floor((p_i+k_i)/10), digits e_i=(p_i+k_i)%10. Set g=k_L, L'=L+g, append e_L=1 iff g=1; p'_i=e_i+e_(L'-1-i). Ordinary pairs are i<L/2 (floor); source ports l_i=k_i,h_i=k_(L-i). These are the original semantics including parity and center.

If a target full18 interval [a,b] has length>=3, its inverse interval [a-g,b] exists and is uniform 18 or uniform9 with both wires 0 at every port. On F, both reflected normalized digits equal9 at every cell. Their possible raw values are8,9,18. Raw8 requires both incoming carries1 and both outgoing carries0, and is incompatible with even one adjacent cell with both normalized digits9. Hence an interval of length>=2 consists wholly of9 with matched00 or18 with matched11; mixing is excluded by the shared carries. On G, neither endpoint of the new word is18 (new leading digit1), and the constraints give both normalized digits9 on [a,b-1]. At a-1 use the known reflected normalized digit9 and the adjacent low outgoing bit; at b use the known low normalized digit9 and adjacent high outgoing bit. In the18 case raw8 would contradict the adjacent outgoing1, so both extensions are18 (unobserved incoming bits can be0); in the9 case the known incoming0 forces raw9 and the other incoming0 follows from the adjacent outgoing0. Thus the inverse interval is homogeneous, of length b-a+1+g. This argument is in full coordinates, valid across the center.

Conversely, a source maximal full raw18 interval [u,v] yields a continuous target18 core [u+1,v-1] on F, [u+1,v] on G, by forced carries through adjacent18. A source maximal raw9 run has constant wire bits throughout (q=9 transmits each carry). For matched00 its 18 core is [u,v] on F or [u+1,v] on G; matched11 yields a zero core of the same lengths; opposite wires yield a nine core. The same core statements hold for ordinary subintervals, entirely in the target ordinary range since its halfwidth never decreases. A protected matched11 nine at a source clock would make >=D-1 ordinary lows at the next clock, impossible. (No assertion about the last row's wires without its successor.)

Each protected ordinary18 or matched00 nine gives an ordinary18 core of length >=D-2>C, hence a protected target18 by the cutoff gap. Distinct such source runs cannot feed the same target maximal18: inverse homogeneity would place both source cores in a single source maximal homogeneous run, contradicting distinctness. Conversely, a protected target ordinary18 has inverse homogeneous interval whose ordinary source part has length >=D-1>C, because the target halfwidth increases by at most one (new ordinary slot from true odd center only on G). It therefore belongs to a protected source18 or matched00 nine. Its interior intersects the source's forced target core, establishing precisely the inverse of the forward map. This proves A'=A+M; constant total r gives the other identities. All actual wire signs are tracked by the true carries. No finite-width extrapolation.

## Full physical length drift (centers handled exactly)

For a protected ordinary run, take the maximal full raw interval containing it and its reflected interval, counting a central interval once. Let Q_t be the number of full protected18 intervals; Lambda_t their total lengths. Let J_t be the number of full protected matched00 nine intervals; U_t their total lengths. Then A_t<=Q_t<=2A_t, Lambda_t>=2D A_t. The same core/inverse bijection applies to the full intervals (reflection equivariant); in particular Q_(t+1)=Q_t+J_t. For the target maximal full interval its entire inverse lies in the corresponding source maximal interval, so target length <= source length-g_t. Thus

    Lambda_(t+1) <= Lambda_t + U_t - g_t Q_(t+1).
    E_t = Lambda_t - 2D A_t >= 0.
    E_(t+1) <= E_t + (U_t - 2D M_t) - g_t Q_(t+1).

In particular sum g_t Q_(t+1) <= Lambda_s + sum U_t - 2D A_(s+H). The recharge contribution is a real source length, not a count and not a bounded constant. Full intervals avoid false halfwidth drift at a G parity change: Lambda equals twice the ordinary protected18 length plus 1 iff the true odd center belongs to a protected full18 interval.

On a fixed macro [s,s+H] whose high ranks agree at its two ends, every M_t=0, Q constant, and

    Lambda_(s+H) <= Lambda_s - Q * G_macro.

For Q>0 and G_macro>0 this rules out an exactly recurrent protected18 length profile, even if fronts translate. A fresh matched00 recharge cannot recur inside a constant-high-rank macro. No assumption of fixed signs of the surviving opposite-nine stocks.

Every 18 consecutive true steps contain a G: otherwise a fixed decimal width L would persist; in each adjacent pair at least one source has nonzero units digit (if zero, the next units digit is the positive leading digit). Its reversal is >=10^(L-1), and the other reversal is >=1. Nine pairs increase the value by more than the entire width-L range. Thus G_macro>=floor(H/18). For a birth-free interval of H steps and Q>0,

    Lambda_s >= 2D A_s + Q * floor(H/18).

Consequently no *one infinite chronological cutoff plateau* can contain any protected18 or matched00 nine: finitely many births, then strictly draining finite high-length reserve. A finite macro with positive high rank must either spend length, spend a nine rank, or leave its common plateau/LowBound hypotheses. Leaving the plateau is not asserted to be a physical collision or Bad.

## Charged weight corollary

Use the supplied MixedStockWeight only if its charged-cut hypotheses hold for the chosen interior cut of every protected run. Raw18 has (1,1) at an interior cut, protected nine either opposite or00 at any source clock with bounded successor. Hence sum weights = N_t+M_t. With B_t=max(last l,last h) in that supplied inequality,

    LowCount_t + 1 - B_t >= r-A_t+M_t.
    sum (LowCount_t + 1 - B_t - (r-A_t)) >= A_(s+H)-A_s.

This is an exact temporal surcharge budget; no cost is charged repeatedly for the same converted nine. If the last stock is opposite or18, B_t=1. For a protected recharge gap the stated n+k bound remains; a universal average >=2 per gap is NOT proved. An individual matched00 event pays the extra unit but cannot repeat in a stable-high-rank macro. This isolates the missing bridge from per-clock resource to repeated recharge.

## Scope and precise remaining global bridge

Cofinal finite rectangles from maximal extraction are not an infinite chronological plateau; the incoming Lambda_s and the lengths U_t at the at-most-r conversions can be arbitrarily large. Nor does maximal count imply bounded residual nonstock length, or a bijection of raw9 ordinals. Thus negative drift on these finite macros does not contradict cofinal extraction. Need either a single chronological common-cutoff plateau containing high stock, a uniform bound on its incoming excess E_s plus replenishment excesses U_t-2D M_t relative to the number of G clocks, or an actual global argument controlling rank/cutoff exits and re-entry. The zero-high, all-opposite-nine alternative remains. No cofinal Bad assumed. The supplied charged inequality cannot by itself supply this physical length bridge.

## Finite controls

Independent Python literal integer reverse-add plus full carry reconstruction: 3,880 transitions (including the first 1,300 literal196 steps and deterministic off-seed symmetric decimal words), 9,766 long18 inverse instances, 453 matched00 inverse renewals, 4,877 nonempty qualifying cutoff plateau edges (counting cutoff choices), of which 349 recharge edges and 4,836 positive-high edges (1,835 G, 3,001 F, 751 central-high). Assertions checked the rank identity, length drift, and lower length bound. The first 1,300 literal196 steps had zero nonempty qualifying plateau edges at tested cutoffs; the qualifying controls are off-seed, not evidence of actual extraction. No Lean executable available. No sorry/admit/native_decide, no changes to definitions, no branch or PR.
