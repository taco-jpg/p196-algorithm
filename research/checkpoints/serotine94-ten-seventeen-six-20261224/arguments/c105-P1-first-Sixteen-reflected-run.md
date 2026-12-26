# Full reflected states of the same first-Sixteen run

Status: SOURCE_ONLY_UNCOMPILED. P196 remains undecided. Three new Lean modules expose four public endpoints with full4, full9, full12, 和 full14 applications, totaling39 explicit inputs. Existing frozen geometry 和 entry packets are unchanged.

## Exact state reflection

For j<L, the complete actual state at L-j equals

    (overflow(j), high(j), low(j),
     if carry(q,L)=0 then -1 else output(q,j), true).

The delay is an Int in the Lean statement. The formula retains the no-growth -1 sentinel 和 the started flag. It does not replace every row width with one common reflection index.

Let n=WP. For 0<j<=n, paired P-input symmetry 和 two existing DecimalDigits.column_equation instances give, with s=state(j) 和 t=state(n-j+1),

    X(s)+11*(tP.low+tP.high)=X(t)+11*(sP.low+sP.high),

where X=delay.toNat+low+10*high. L/K/J/I each have width n+1, so their low/high ports swap between these two states. Consequently

    S(j)%11=S(n-j+1)%11.

The source proves this general identity directly from the actual carry equations. It extends the frozen special centre result 和 does not alter or rerun it.

## Full terminal transport

Fix the SAME retained first-Sixteen witness k, 和 set r=n-k. Every old full Zero column, old current profile, old PNineLowerSixteen result, upper growth/residue, 和 current/next fits remain in the returned predicate.

All P..D states are transported at their own index W(row)-k by the complete state formula. The more specific fields are:

| Row | Reflected index | Exact transported state |
|---|---|---|
| P | r | growth1; original P.high/P.low swapped; delay outputP(k); started true |
| L/K/J/I | r+1 | growth0; each original high/low swapped; delay -1; started true |
| H | r+1 | (1,1,1,7,true) |
| G | r+2 | (0,0,0,-1,true) |
| F | r+2 | (1,1,0,4,true) |
| E | r+3 | (0,0,0,-1,true) |
| D | W10-k | the complete general state formula, retaining its actual overflow 和 ports |

Tuple order is overflow, low, high, Int delay, started. No extra R-row fit is inferred; the prior tracked theorem supplies P..D fits.

Actual H symmetry gives qH(r)=16. The score relation gives S(r+1)=S(k) modulo11. Applying the existing upper_score_column at r yields S(r)%11=5 or7. Thus r itself is not a residue9 P1Nine/PNineZeroUpper entry. At r+1 the H delay is7, so the lowerZero H profile does not hold there.

## Complete reflected lowerZero interval

For every old index v satisfying i<=v 和 v+2<=k, set w=n-v+1. Three different old positions supply the four lower states:

| Reflected row at w | Old position used | Exact new state |
|---|---|---|
| H | v | (1,1,1,0,true) |
| G | v+1 | (0,0,0,-1,true) |
| F | v+1 | (1,0,0,0,true) |
| E | v+2 | (0,0,0,-1,true) |

The second old column is strictly before k. Its full PNineLowerZero predicate supplies F.high0 和 F input0. The third position may equal k; the retained exit still has current E00. These exact restrictions prevent an off-by-one replacement of the F16-exit state by a Zero state.

The entire upper state is also retained: at w, P reflects the old P state at v-1, while L/K/J/I reflect their respective old states at v. P's exact reflected delay is outputP(v-1). No particular P1 or PNineZeroUpper upper mask is inferred from these relative identities.

The score relation transports UpperResidue(0 or9) from v to w, 和 actual global growth transports UpperGrowth. Since the entry has H.low1, i>0 和 hence v>0. This gives w<=WP. Equality would contradict the existing physical_upper_boundary_score range5..7, so w<WP. Explicit P-width dominance gives all row1..10 current fits at w.

The returned ReflectedZeroEntry therefore includes full lowerZero, all four exact lower states, complete staggered upper states, upperGrowth, upperResidue, 和 every current fit. No future fit or new binary premise is introduced.

## Even-centre interval barrier

The packet incorporates the root-supplied stronger use of the existing centre theorem:

    for every c, WP=2*c implies k<c or c<i.

If i<=c<=k, the old track gives S(c)%11 in{0,9}. The frozen physical_upper_centre_score gives equal residues at c 和 c+1. The current H input is9 when c<k and16 when c=k. The public score-column identity would then require twice the tracked residue to equal9 or5 modulo11, whereas the possible doubles are0 or7. This excludes the entire interval from the even centre without assuming a half-width inequality.

If WP=2*c, c<i, 和 i+2<=k, the specific reflected entry from v=k-2 lies at

    w=WP-k+3<i.

The exact earlier ReflectedZeroEntry is included in the returned predicate. This is a conditional earlier entry, not a proof that its next first-Sixteen exit decreases. Short runs, the left-of-centre branch, 和 odd WP remain explicit. No global contradiction or infinite descent is claimed.

## Same original history

The original full14 endpoint preserves the entire previous entry-room result first. Its second conjunct uses the SAME returned canonical rows 和 retains the entire earlier per-entry result before appending the reflected-run predicate. The old UpperTrackedFirstSixteen projection is exact 和 separately parsed.

Admissibility 和 every width relation come from those same rows 和 the existing historyWidth definition. Current P fit gives the small-length arithmetic required by the fixed offsets. No original assumption, current/future fit premise, replacement history, or stronger terminal hypothesis is added.

The generic full12 supplier requires only the public tracked predicate 和 explicit actual width/map conditions. It does not import FirstSixteenFollowing or BalanceSevenZeroTail 和 does not require the earlier P1 selector or the original H prefix. This preserves reuse by Direct's independently supplied tracked exits.

## Verification 和 remaining research

All source/audit bytes, full public types, every-argument applications, qualified axiom queries, exact old-predicate preservation, 和 original-row projections are saved. Native compilation 和 imported axiom audits remain pending. Accepted providers are reused without proof execution.

The actual remaining question is whether the staggered upper formulas force a reusable earlier upper profile, or whether a new first-Sixteen selected from an earlier entry is strictly smaller. Neither follows from the present interval transport alone. The reflected H16 residue5/7 和 H-delay7 at r+1 explicitly prevent treating either of those positions as the desired lowerZero/residue9 entry.
