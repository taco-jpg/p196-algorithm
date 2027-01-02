# Two-tip timing gates for variable-calendar Opp9 renewal

2027-01-02. Companion to [the 45-clock delayed pulse relay](README.md), using the actual normalized central map and left-front rules in the existing normalized-center-return and stack-head-budget checkpoints. This is a local arithmetic and calendar restriction for *persistent separated* opposite-port 9 gaps. It does not rule out contact-changing regeneration and does not prove a decimal Lychrel seed.

## Setup and true physical assumptions

An actual folded raw row has a left strict ordinary tip, a nonempty gap consisting of raw9 pairs with opposite ascending/descending carries, and a right strict **ordinary pair** (the central substring has padded length at least2). Require genuinely separated tips throughout each considered update; if a gap collapses or a trimming removes the entire ordinary right front, this argument stops rather than treating a fictitious stock or center. In particular a growing step used below must leave actual distinct strict fronts. A true odd center inside the central substring is permitted and is handled by its actual padded reversal. No arbitrary clock or carry control is assumed.

Normalize both tips to low values x,y in 0..8: if the left actual tip is low, x is that raw tip and y is 18 minus the actual high right tip; if left is high, complement every local raw coefficient and both carry bits first. The normalized central substring X from the existing exact central formula thus has outer sum Qout=18−y>=10. This is an arithmetic gauge of local columns, not an alteration of the original decimal numeral or its true head.

For actual G, the existing left-front rule gives x'=8−x. For the right side, let P=10^(central padded length), Z=X+R(X)−P; its units are Qout−10, and the actual G central next X'=10P−1−Z has leading9 and units19−Qout. Therefore its new outer sum is28−Qout and normalized low tip y'=8−y. The common orientation flips; both strict low coordinates undergo the same involution.

For a real F that pops neither side, let a be the actual normalized ascending input to the left tip, b one minus the actual high incoming carry into the outermost high digit of X. They are binary. The emitted low-oriented sums BEFORE common reorientation are

    L=2x+1+a, Rlow=2y+1+b.

The left formula is the exact opposed-gap input pair addition. For the right, the actual center Z outer sum is 2Qout−20+h (h its actual incoming high carry); its complementary low sum is 18−(2Qout−20+h)=2y+1+(1−h). Thus b=1−h. A sum9 is a pop possibility (trim or disappearance), excluded in this no-pop case. If neither pops and the gap remains opposite-port, the two low-oriented sums must both be strictly below9 or both strictly above9, i.e. the orientation change is synchronized. Then both normalized tips use the same choice of identity or complement18, equivalently x'=min(L,18−L), y'=min(Rlow,18−Rlow).

## Calendar-independent straddling obstruction

Call a pair straddling if one normalized low tip is <=3 and the other >=5. An F cannot preserve a separated opposite-port gap from this pair: the smaller emits at most8, the larger at least11, and neither can pop at9. The two orientations disagree irrespective of actual input bits. A G preserves straddling, since x,y both go to8 minus themselves.

Any actual G run has length at most3 by the genuine autonomous head formula (as in the prior stack-head-budget theorem). Hence from a straddling configuration one cannot continue with the same separated Opp9 gap indefinitely: within at most four further clocks either contact occurs or an F fails the opposite ports. This is not a palindrome claim. In the published 45-clock relay the t44 actual tips2 and13 give normalized pair (2,5), so no alternative actual head choice at that configuration could rescue the same persistent separated gap, even though its observed next clock is F. No further literal trace is needed for this consequence.

## Nonpop discrepancy and compulsory pop timing

Write delta=|x−y|. A real G keeps delta. On a coherent no-pop F, common orientation implies

    delta' = |2(x−y)+a−b| >= 2 delta−1.

Thus once delta>=1 it never decreases during an interval of no pops, and after f such F clocks, delta_final−1 >= 2^f (delta_initial−1). Since delta<=8, a delta>=2 interval cannot include arbitrarily many coherent no-pop flats. This is independent of full cap widths and arbitrary real G interleaving.

There is a sharper timing gate at a pre-F pair with no tip4 and delta>=2. If both tips lie in the lower half, only pairs {0,2},{0,3},{1,3} are possible. The first two inevitably map to strict straddle; the last avoids straddle only by carry1 at tip1, producing normalized4 and another tip7 or8. In the upper half, the analogous possibilities {5,7},{5,8},{6,8} give only the last, carry1 at tip6, producing4 and another tip0 or1. Pairs on opposite strict sides are already straddling and impossible as above. Consequently a no-pop F that can continue without contact at delta>=2 and no4 requires unordered pair {1,3} or {6,8}, and produces one tip4 and another extreme <=1 or >=7.

This extremal configuration is preserved under any actual G. On its next F, if neither pops and the orientations match, the pair becomes strictly straddling; otherwise the orientations already fail. Therefore a noncontact indefinitely continuing gap must pop at that next F (the exact4 tip). In particular for delta2, current {0,2} or {5,7} requires an odd number of preceding G before its next no-pop F to reach the permitted phase, whereas {1,3} or {6,8} needs even parity. The statement refers to an interval with neither tip already4, and not to a contact reset.

## Exact stable adjacent phase

If ordered tips have y=x+1 and a no-pop F preserves delta1, the absolute difference equation forces the smaller tip's input1 and larger tip's input0. Let i=min(x,y), so i∈0..7 in this stable adjacent phase. A G takes i to7−i. An F with those required bits has the exact partial map

    i       0 1 2 3   4 5 6 7
    F(i)    2 4 6 pop 7 5 3 1.

At i=3 the larger tip emits9; this is no longer a coherent no-pop F. Other bit choices that remain coherent can only enlarge delta, triggering the preceding timing constraints. Thus in a stable adjacent no-pop interval the strict GF min-index map is

    i        0 1 2 3 4   5 6 7
    GF(i)    1 3 5 7 pop 6 4 2.

Its unique directed chain is 0→1→3→7→2→5→6→4→pop. No such stable phase can traverse 8 genuine consecutive GF blocks without a pop or change of discrepancy. This is a deterministic timing condition that can constrain a proposed multi-clock self-generated pulse; it is not permission to choose the required ascending or descending input bits.

## Formal status

`Opp9TwoTipTiming.lean` is a standalone finite local arithmetic draft formalizing both G/F normalization maps, straddle preservation/exclusion, discrepancy inequality, adjacent carry correlation, large-pair compulsory timing and the stable GF table. Exact finite checker verifies the same all-bit cases and the 8-block obstruction. Strict Lean4.19 and official checker pending unless independently replayed. The actual two-front carry/center adaptation and arbitrary-clock conclusions above are paper arguments. No new cap scan, no extended 45-clock trace, and no all-time recurrence.

## Genuine alternate central transfer already present in the 45-clock source

The two-front timing gate identifies the need for a left pop in a different four-clock center role. Starting at its verified t12 state X=8438 (left strict low4, right high16, normalized right low2, head15), the actual central factor under GFGF gives:

|X|flag|padded Z|next normalized X|right trim|
|---|---|---|---|---|
|8438|G|6786|93213|0|
|93213|F|24452|75547|0|
|75547|G|50104|949895|0|
|949895|F|548844|5115|1|

The last Z trims the outer5/4 pair then complements 4884. Every clock flips the common orientation, so this returns its original orientation. If left did not pop at the first F, it would move normalized4→8 while the right moves6→4, then G gives0,4. The final right trim complements, but left normalized0 cannot produce that orientation flip. A left pop on the first F is essential.

The two-ends researcher read back these exact t12..16 rows from the **already existing** L=M=120 delayed-pulse reference, without extending its trajectory. Central literal strings retain true padded width:

|time|head|left index|left raw|right index|right raw|literal center substring|
|---|---:|---:|---:|---:|---:|---|
|12|15|132|4|253|16|8438|
|13|6|133|14|253|6|06786|
|14|13|132|4|253|14|75547|
|15|4|133|14|253|4|050104|
|16|8|133|8|254|10|5115|

Thus the actual earlier left pop at t13→14 lands at normalized4, as required. This is a genuine nondepleting GFGF transfer: both fronts advance1 across the macro, the gap is unchanged, central length returns4, global width grows2, and the center switches 8438→5115 with head15→8. All rows already belong to the independently verified 45-clock safe family and its guard insertion argument. The displayed role is not a new computational horizon or a free prescribed calendar.

The missing complementary role must take the actual now-reached center5115 (with its actual head/left pulse stack and true ports) into a reusable 8438 role or another safe recurrent class. No such return is established. In particular the overall 45-clock source still fails the separated-gap condition at t45; this intermediate nondepleting transfer alone is not an all-time proof.
