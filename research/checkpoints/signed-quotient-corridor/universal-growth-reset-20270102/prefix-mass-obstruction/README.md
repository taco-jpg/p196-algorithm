# Bounded local weights and rootless mass in the growth-reset inverse language

2027-01-02. Exact weighted obstruction to an unrestricted or merely finite-prefix-filtered growth-reset inverse cover. Not a general inverse-selection impossibility, not a bound on all palindrome hit times, and not a decimal Lychrel existence proof.

Providers: original universal growth-reset and inverse grammar [INVERSE_GRAMMAR.md](INVERSE_GRAMMAR.md), independent replay main `1448e2594473eb169297b7f82c590d963f93ccce`; [rootless reduced-prefix theorem](ROOTLESS_PREFIX.md), main `e884c993861c1d8d8a44efa7fa401d06ea3d0075`; weighted deficit criterion and earlier natural-measure prefix losses, main `f0b35701`; HeavyFGTransport main `025eeb67b3d43eff64f97c98d1ec902718f83f63`; literal weighted growth-hit source bound, main `1638caebae854118efc2efa93fb4c979c3568ea5`. The latter one-event bound is not used as an all-time probability estimate.

## Actual growth-epoch chronology

A positive N of true width M which grows to Y=A(N) has A(Y)=W=11D, with D of true width M, where A is the original reverse-and-add. Index such reset outputs W by M=width(D), rather than width(W). Consecutive actual growth source widths increase by one, whether there are zero or several intervening flats. If W has width M+2, the second clock was a G, so the next reset output is A(W), overlapping the previous reset window; its growth source is Y, reached at positive age. If W has width M+1, the second clock was F; continue its actual flats until the next growth and take one further step. All intermediate and arrival nonpal tests are required for the safe partial transfer. This is a deterministic partial map T_M between actual reset-output sets at successive indices.

Use the existing exact inverse grammar. For each ordinary pair (x,y) of D in **LSD-side, MSD-side order**, exterior port (l,h) and next port (L,H), the common old raw q satisfies

    q=x+9h=y+9L,  0<=q<=18,
    0<=q+l−10L<=9,  0<=q+H−10h<=9.

Initial port01, actual terminal as in the provider. Equal d in1..8 gives L=h with H free. Equal9 with h=0 is only 00→00; with h=1 it gives L=1, H free. Opposite (9,0) is exactly 10→10. Equal0 with h=0 gives L=0, H free; if l=0 then h=1 is impossible. Every accepting tape has a genuine growth parent of width M, and every literal parent has some accepting cuts.

## 1. Same-width rootless exterior replacement, even after the mod11 filter

For any accepted D with at least three ordinary pairs (M>=6), choose one accepting cut path and let (u,v) be its cut after three pairs. Replace just the first three pairs by matched digits (r,r),(9,9),(d,d), r∈{2,4,6,8}, 1<=d<=8. The exact prefix path

    01 → 11 → (1,u) → (u,v)

is always legal, reaching **any** desired original cut. Its raw prefix is (r+9,18,d+9u). Preserve all remaining pairs, cuts, and the true terminal, including a possible genuine odd center. The resulting D' is accepted at the same width. Its every growth parent is rootless by the verified rootless-prefix theorem, since r+9 is odd and at least11, followed by18. It has physical safe two-clock realizations: the old raw odd ensures N' nonpal; second18 forbids the exceptional growing palindrome (even if r=2); adjacent reduced r+9>=11 forces multiplication carry, so W'=11D' is nonpal.

This also works on **literal source integers**: keep every original source digit inside the retained cut, choose only the six outer digits using the new three raw columns. The true leading digit stays positive (outer raw>=11). Correct initial/final carries ensure uniqueness of the entire original normalization. Preserve the residue modulo11 if desired:

* Odd M: reflected source digits have the same parity in the alternating sum; the relative prefix contribution is r+d−9+9u. The possible r+d fill every integer3..16, covering all residues modulo11. Select r,d to match the previous prefix contribution, retaining the entire old interior and true center.
* Even M: choose r=2,d=5. First raw11 has low digit a0 in2..9; third raw5+9u has low a2 in0..5 or5..9. Second raw18 has unique split9,9 and zero alternating contribution. The prefix charge equals 2(a0+a2)−11−(5+9u). The sums a0+a2 fill intervals [2,14] or [7,18], both containing eleven consecutive integers. Hence every required residue is attained by legal literal splits.

Thus the replacement preserves membership even in the class having an actual divisible11 growth parent, and on literal sources it preserves the original residue, not just divisibility of W. The replacement image remains within the safe two-clock reset language.

## 2. A new internal blocker that defeats any finite-prefix filter

Take five consecutive ordinary paired symbols of D in the order used above,

    (9,9), (9,9), (9,0), (0,0), (0,0).

In any accepting inverse cut path this forces the old raw block

    18,18,9,0,0.

Proof: the asymmetric (9,0) requires cut10 and stays10. The preceding equal9 must emit outgoing low1 into it, so its incoming high bit is1 and raw18. The first equal9 also must have incoming high1: otherwise its only possibility is 00→00, leaving the second high bit0. It too has raw18. The asymmetric pair has raw9 and its next port10; the first zero therefore has raw0 and outgoing low0. At the next zero, low0 makes incoming high1 impossible, so it also has raw0.

This **cannot occur anywhere in an ordinary folded F image**. The exact relevant flat column rules are:

* Output18: 00→00 with old raw9; 10→01 with old raw8; 11→11 with old raw18. In particular the off-diagonal case cannot emit a second18 (from 01 the maximum is17). Therefore two consecutive18s require diagonal ports throughout.
* Output9 from diagonal: 00→01 with old raw4, or 11→10 with old raw14. Either leaves an opposite port.
* Output0: 00→00 with old raw0; 01→10 with old raw10; 11→11 with old raw9. Two consecutive zeros require a diagonal starting port.

Combining them, 18,18,9,0,0 has no F preimage. These are exactly the genuine local paired carry/output equations; no chosen terminal or nonphysical delay is used. In particular the shorter block 18,9,0,0 alone is **not** a proven obstruction, because the 10→01 case for a single18 must be retained.

If the exterior of D is matched r>=2, all its actual growth parents have outer raw r+9>=11, so none can be a G image either (a growing output has leading1 and outer raw at most10). Thus every growth parent of such a D containing the internal blocker is rootless, even when its exterior prefix avoids the prior two-column rootless constraint.

### Seven-pair insertion into any retained prefix/suffix

Let (l,h) and (L,H) be the actual cuts before and after any chosen seven-pair interior interval of an accepted D. Replace those seven ordinary pairs by

    (a,a), (9,9), (9,9), (9,0), (0,0), (0,0), (b,b),

where 1<=a,b<=8. The exact path

    (l,h) → (h,1) → (1,1) → (1,0) → (1,0)
          → (0,0) → (0,L) → (L,H)

connects **every** pair of external cuts. Its raw sequence is [a+9h,18,18,9,0,0,b+9L]. The unchanged prefix may include any finite retained valid exterior or literal digit constraints; the unchanged suffix and actual center are exactly the old accepting path. No extra physical columns, width change, or independent terminal choice is made. All actual growth parents of the resulting D' are rootless by the internal blocker if the retained matched outer digit was at least2.

For literal source N, change only the fourteen actual digits of the seven pairs, leaving the remaining literal digits fixed. The preserved full carry cuts imply exactly the same interior normalization outside the block, and G is unchanged. The new row N' is nonpal because it has raw9; the growing Y' is nonpal because raw18 excludes the exceptional hit; the asymmetric reduced pair ensures a multiplication carry and nonpal W'=11D'. This is a genuine safe local replacement within a two-clock reset, not a long trajectory.

The residue modulo11 can again be preserved exactly:

* Odd M: relative alternating raw contribution of the seven-pair block is a+b+9(h+L)−9. All integer sums2..16 are attainable with a,b∈1..8, so pick the required residue and choose arbitrary legal splits.
* Even M: select a=b=1. First raw1+9h permits at least two consecutive low digit choices (0..1 for h0, 1..9 for h1); the raw9 at index3 permits all10 choices0..9. Their relative parity signs are opposite. Holding all other pair splits fixed, their total alternating residue contribution is 2(a0−a3)+8−9h. The differences range through [−9,1] for h0 or [−8,9] for h1, covering every residue modulo11. Preserve the old charge by these two actual split choices.

This defeats any restriction based solely on a fixed retained exterior prefix while still allowing all accepted suffixes (and the optional divisor11), provided the retained exterior is matched r>=2 and the physical word is long enough to contain seven ordinary pairs beyond it. The result does not defeat a nonlocal or dynamically maintained support which excludes the internal blocker too.

## 3. Quantitative mass consequence, no independence assumption

Let a chosen finite-width class be the full safe reset-source language above, or a nonempty language specified by a fixed retained prefix, full accepted suffixes, matched outer r>=2 and optional 11|N. For each member select one allowed replacement with the prescribed cut/residue. The choice can be deterministic (lexicographic minimum among finitely many options). This maps every member to a member of the same support whose every reset growth parent is rootless. At a fixed width the changed positions are the fixed first three pairs in Section1, or seven pairs just beyond the retained prefix in Section2.

For literal sources a target of the replacement map has at most 10^6 or 10^14 possible original sources respectively, since all other literal digits are exactly retained. For D tapes alone, the corresponding bounds are 12^3 and 12^7, the entire alphabet of ten matched and two opposite pairs. The bounds do not assume independent choices, unique accepting cuts, or unmerged literal source fibers.

Suppose a nonnegative weight on this support has uniform bounded replacement distortion: weight(x)<=C weight(new x), for one finite C independent of width. This is in particular true of any strictly positive fixed finite-range product weight on literal digits or legal carry-decorated symbols, or on D pair symbols, including phase tags retained by the replacement (or separately bounded overall tag factors), and arbitrary overall width normalization. A bounded number of symbols changes; all actual carry labels outside the retained cuts are unchanged. With fixed finite alphabet and finite context radius, only boundedly many factors can change, and the ratio of their positive local weights has a finite uniform bound. It also permits more general correlated weights satisfying this replacement distortion condition. It does not cover weights with zero support at the image, or whose distortion increases without bound with width.

Group source weights by the chosen replacement output. Each group has at most K sources for the constant K above and each source weight at most C times its output weight. Summation gives

    total mass <= K C * mass(rootless subset).

After normalization the rootless fraction is at least 1/(KC), at every sufficiently large physical width. For a literal-source weight, induce the target weight on actual reset outputs W=11D by summing the source weights over each literal reset fiber. All source mass of our rootless subset contributes to rootless reset targets, regardless of coalescence. For a D-tape weight, D->11D is injective. In either case the rootless target fraction is at least the same fixed positive constant.

Every rootless reset target has zero incoming from the actual safe preceding epoch T_(M−1), since its growth source would be reached at positive age (including overlapping GG). Thus the normalized inverse-cover deficit E_M for this class is bounded below by 1/(KC) at every sufficiently large width where the modified support is nonempty. If support becomes empty the proposed cover is already inapplicable. The cumulative deficit diverges. A summable-inverse-budget existence criterion **cannot** succeed with these full-support bounded local weights, even after merely finite-prefix filtering as above. This strengthens the earlier failure of simple split-product weight and bounded prefix filters; the proof is a uniform same-width surgery, not an extrapolated finite-prefix census.

This does not establish any upper bound on the actual first-hit count of one given finite cohort, since it is a target distribution obstruction. It leaves a genuinely restricted source support avoiding all such internal blockers, unbounded-context or singular weights, or an exact rooted selection open. No Lychrel existence or impossibility claim follows.

## Verification scope

`GrowthResetPrefixMass.lean` is a standalone local arithmetic/finite mass draft (exact blob `f5fcedbf7e8a2a33a834e615b517da7794536f2d`). It includes all-cut prefix/replacement paths, real carry-based F18/9/0 exclusions and internal block forcing, residue selectors for both true parities, and grouped finite mass inequality. The attached runtime was reset and the existing Lean executable unavailable; **strict Lean 4.19 and official checker are pending** unless a separate exact-blob receipt is provided. The original full-word replacement argument and support/chronology embedding are paper adapters.

The standalone `prefix-mass-check.js` uses exact local port arithmetic and literal BigInt original clocks. Independent V8 execution PASS: exact F18 rules include the essential off-diagonal 10→01 case; exact F0 and diagonal F9 rules; all four accepting blocker paths force18,18,9,0,0; 1024 all-cut connector cases; 160 literal same-width replacements at both actual parities, max width161, preserved actual residue mod11, unchanged inner digits/reduced pairs/cuts, real G and following step exactly W=11D, all source/output rows nonpal. These checks corroborate the all-width symbolic proof, not a finite-horizon safety inference.
