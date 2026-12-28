# Task39 whole source/API review

## Outcome

The current source/API review passes for `P196.Actual196NongrowthAdjacency.TenFourSeventeenOneReturnFrontier` at `07df3596843e19739c31fcef5259f96af74bebba`. The complete 29,682-byte source 和 5,231-byte original audit agree at both full public interfaces. No source correction is requested. This result is source-only; actual Lean parsing, compilation, object replay 和 imported native audit remain pending. [Current source](https://github.com/taco-jpg/p196-algorithm/blob/07df3596843e19739c31fcef5259f96af74bebba/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/sources/TenFourSeventeenOneReturnFrontier.lean.txt); [original audit](https://github.com/taco-jpg/p196-algorithm/blob/07df3596843e19739c31fcef5259f96af74bebba/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/sources/ImportedAudit.lean.txt); [complete API](https://github.com/taco-jpg/p196-algorithm/blob/af2ddd35418dce5e7d653f6fb3161d2a1fe985b2/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/API_BINDINGS.json).

The main theorem takes an actual canonical orbit196 row of width `W >= 5` with folded prefix `[10,4,17,1]`. It retains three nongrowing predecessors at unchanged width, then a growing predecessor at width `W-1`. It proves `W >= 9`. The second bit `a` in the oldest row remains binary 和 unselected.

## Exact retained history

| Witness | Actual clock | Width | Folded prefix | Low carries 0..4 | Reflected carries |
|---|---|---|---|---|---|
| p | k-1 | W | [5,2,8,10] | [0,0,0,0,1] | [0,0,0,1,1] |
| q | (k-1)-1 | W | [2,11,3,15] | [0,0,1,0,1] | [0,1,0,1,0] |
| r | ((k-1)-1)-1 | W | [1,5,11,17] | [0,0,0,1,1] | [0,0,1,1,0] |
| s | (((k-1)-1)-1)-1 | W-1 | [10,4+9a,7,9] | [0,1,a,0,0] | [1,a,0,1,1] |

For p, q, r, reflected entries are carries at W through W-4. For s they are at W-1 through (W-1)-4. These are exact nested natural clocks. Each row retains its canonical proof, admissibility, total carry, nextWidth equation, complete join to its successor 和 both carry vectors. The existential witnesses are actual orbit rows, selected through canonical predecessor representation, rather than independent locally compatible arrays. [Both complete theorem bodies](https://github.com/taco-jpg/p196-algorithm/blob/07df3596843e19739c31fcef5259f96af74bebba/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/sources/TenFourSeventeenOneReturnFrontier.lean.txt).

## Algebra behind the new cells

The exact nongrowing cell has source coefficient x, incoming low/high bits l,h, output y, next bits a,b:

`a=floor((x+l)/10), h=floor((x+b)/10), y+10(a+h)=2x+l+b`, with `x<=18` 和 `a,b<=1`.

For (l,h,y)=(1,0,8), a=1 would require x>=9, while h=0 forces x<=9; x9,b0 then violates emission. Thus a0, 和 `8=2x+1+b` forces b1,x3. For (0,1,10), a0 would force x9,b1, whose emission is19 rather than20; a1 gives `30=2x+b`, hence x15,b0. For (0,1,3), a0 is similarly inconsistent with the high quotient; a1 gives `23=2x+b`, hence x11,b1. For (1,1,15), a0 forces x<=8, incompatible with h1. Thus a1 和 `35=2x+1+b`, giving x17,b0. This checks all alternatives algebraically. The source exposes all binary carry cases explicitly. No bounded scalar enumeration was executed in this review. [Four new NgCell lemmas](https://github.com/taco-jpg/p196-algorithm/blob/07df3596843e19739c31fcef5259f96af74bebba/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/sources/TenFourSeventeenOneReturnFrontier.lean.txt).

The inherited NG solvers then connect exactly twelve cell applications across the three profiles. The first row uses output sequence10,4,17,1; the second5,2,8,10; the third2,11,3,15. Every cell's next low/high bits are passed into the following cell. The fourth coefficients10,15,17 和 their carry wraps are retained, not replaced by an unwrapped representative.

## Why all three earlier rows are nongrowing

The first profile invokes the complete literal Task36 exclusion of a growing predecessor for output[10,4,17]. Growing outer10 forces source9, lowcarry1=0 和 reflectedcarry1=1. Second output4 then forces source14. Its third emission has a first residue at most9 和 a reflected residue at most5, so it cannot be17.

For output[5,2], growing head forces source14; the reflected summand in the second output is at least4, contradicting2. For output[2,11,3], growing head gives source11; the second scalar forces source18, making the third reflected summand at least8, contradicting3. These are complete previously reviewed private proofs copied literally, with current donor bodies 和 origins checked. [Task36 donor](https://github.com/taco-jpg/p196-algorithm/blob/7161255334411a5c8239d800dee1976094778c4f/research/checkpoints/actual196-ten-four-seventeen-ten-return-obstruction/sources/TenFourSeventeenTenReturnObstruction.lean.txt); [whole Task36 genuine](https://github.com/taco-jpg/p196-algorithm/blob/7eb46b4d37d91ee9aa0763daaa19d085f36f4044/research/checkpoints/serotine134-ten-four-seventeen-ten-return-obstruction-independent-review/COMBINED_REVIEW.json).

## Terminal growing predecessor 和 the x=9 boundary

For actual[1,5,11,17], the accepted nongrowth outer lower bound is2. Outer1 therefore forces growth. Carry boundedness makes the total carry exactly1, 和 nextWidth gives `L+1=W`. The same actual predecessor consequently has width `W-1`. [Accepted Prefix bound](https://github.com/taco-jpg/p196-algorithm/blob/92af573a93dc23479019fd189ca711318fb086a1/lean/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean); [standalone theorem](https://github.com/taco-jpg/p196-algorithm/blob/07df3596843e19739c31fcef5259f96af74bebba/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/sources/TenFourSeventeenOneReturnFrontier.lean.txt).

Growing head fixes source outer10 和 lowcarry1=1. The next two source coefficients are `4+9a` 和 `7+9b`; corresponding low carries are a 和 b. Reflected carries at L-1,L-2,L-3,L-4 are a,b,c,t.

At the fourth column the source proves:

`17=(x+b)%10+(7+9b+c)%10`, `c=floor((x+t)/10)`.

If b1, the reflected residue is6 or7 和 the total is at most16. If b0,c0, it is7 和 the total is again at most16. Thus b0,c1. The reflected residue is8, so x%10=9. The source bound x<=18 forces x9. The high quotient now forces t1. This preserves the exact x9+t1 wrap; the low recurrence has x9+low3(=0), so lowcarry4 is0. The returned terminal prefix is [10,4+9a,7,9], low[0,1,a,0,0], high[1,a,0,1,1]. Both a values remain possible in the statement.

## Width 和 clock checks

The terminal source has admissible width at least4. Reflection excludes width4 because p0=p3 would say10=9. Width5 would require p1=p3, namely4+9a=9, impossible for a natural a. Width6 would require p2=p3, namely7=9. At width7, p3 is central 和 must be even; its value9 contradicts that. These exhaust all source widths below8. The nextWidth identity then gives originalW>=9. Central parity is an actual field of accepted Admissible, not an added theorem premise. [Foundation Admissible](https://github.com/taco-jpg/p196-algorithm/blob/ff43e5bcd946aefe8ad5928481e7f09acc92ff35/lean/P196/Foundations/LychrelDigitSums.lean).

The inherited clock helper aligns the actual canonical width with accepted `numeric196_width_bounds` using `decimalLength_of_canonical`. It obtains `2W<=k+7`; W>=5 implies a positive clock. The full composition renews this argument on each actual retained row. Each NG nextWidth equation preserves W, so the width premise continues to hold. The terminal theorem is applied directly to retained r at its exact third nested clock, 和 its same predecessor s is returned. No natural subtraction is silently changed into an integer difference, 和 no canonical witness is exchanged for a different row.

## Source/API 和 custody

The endpoints have raw type lengths1144 和3319 bytes, trimmed1138 和3313; both have the exact nine explicit callers `k W d hcanon hW h0 h1 h2 h3`. Both audit examples contain the whole types 和 apply the exact endpoints. All four standard full/raw source/audit maps agree. Both source 和 audit contain precisely the two expected axiom-print commands. The report keeps numeric imported count2. [Complete author API](https://github.com/taco-jpg/p196-algorithm/blob/af2ddd35418dce5e7d653f6fb3161d2a1fe985b2/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/API_BINDINGS.json).

There are32 declarations:30 private 和2 public. Nineteen private donors come from Task36, two from Task37, leaving nine new private declarations. Both complete donor sources were read 和 compared by exact declaration bytes. Author declaration pins include two terminal LF; the independent normalized declaration pin uses one LF, with the exact framing relation checked. The current Task37 whole genuine resolves the author's historical pending-genuine annotation; Task37 remains native pending. [Task37 source](https://github.com/taco-jpg/p196-algorithm/blob/8d3df72fdff1064fc0fe4ba12b3bf261945bf7bd/research/checkpoints/actual196-ten-four-eight-one-return-frontier/sources/TenFourEightOneReturnFrontier.lean.txt); [current Task37 genuine](https://github.com/taco-jpg/p196-algorithm/blob/38ba37f252dcf5b6a183c88a2277981030692d1e/research/checkpoints/serotine134-ten-four-eight-one-return-frontier-independent-review/COMBINED_REVIEW.json); [historical dependency record](https://github.com/taco-jpg/p196-algorithm/blob/af2ddd35418dce5e7d653f6fb3161d2a1fe985b2/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/DEPENDENCY_BINDINGS.json).

All18 complete ordinary references, six retained Git metadata records, exact11 source additions 和 receipt-only child are authenticated. This review executes its own source/API/identity checker. The author's74 source checks, five scalar checks 和 twelve point checks are attributed separately 和 were not executed here. The earlier review-progress checkpoint explicitly claimed no completed genuine review 和 no check count.

## Limits

This is a necessary four-step actual-history conclusion under the stated prefix hypotheses. It does not assert that the input prefix occurs in orbit196, does not exclude all [10,4,17] rows, does not select a0, 和 does not establish a global descent/cycle argument or solve P196. It does not certify Lean elaboration, strict unused-variable diagnostics, compilation, native imported audits or observed axioms. Those remain pending. No originals, log bodies, archives, opaque proof bodies, accepted-proof replay, ref mutation or workflow mutation occurred.

## Findings index

### F01: Whole current source authority

The actual source core contains eleven new source/API/author files. Its sole receipt child preserves both original source/audit authorities. Both complete public proofs, all thirty private declarations, both imported examples, both explicit call lists, both print lists were inspected.

### F02: Complete endpoint contract

The two literal raw types are1144/3319 bytes; their trimmed forms are1138/3313. Each endpoint has exactly nine callers k W d hcanon hW h0 h1 h2 h3. All four endpoint maps recover the exact source or audit bytes; numeric imported count is2.

### F03: Copied utility scope

Nineteen complete private declarations are literal Task36 reuse; two are literal Task37 reuse. All21 whole donor origins, body pins, author framing, current genuine reports match. No donor suite was reexecuted or counted as new mathematical credit.

### F04: Historical Task37 status qualification

The author packet preserves an earlier Task37 genuine-pending status. The current whole Task37 review38ba37/finalcccb2fd,192 source checks plus36 contract checks, resolves that documentary status for these two literal donors. Both donor modules remain native pending; neither is a direct Lean import.

### F05: Accepted actual predecessor interfaces

Canonical existence/positivity, representation_next, decimalLength_of_canonical, value_injective, actual width bounds, carry/emission identities, reflection/central parity, no_overflow_outer_ge_two have the required full types. The helper chooses the actual previous orbit row, aligns canonical width, then aligns every column by value uniqueness.

### F06: First growth alternative

A growing predecessor of output[10,4,17] would force source outer9, lowcarry1=0, reflectedcarry1=1, source second14, lowcarry2=1. Its third emission is at most9+5=14, contradicting17. The first profile is therefore genuinely nongrowing.

### F07: Second/third growth alternatives

For output[5,2], growth forces source outer14 和 a second reflected summand at least4, contradicting second2. For output[2,11,3], growth forces source second18, making the third reflected summand at least8, contradicting3. These reject growth before any NG transport.

### F08: New NG scalar cells

The four new NgCell implications preserve both carry quotient equations plus emission, with both binary carry branches. Their exact solutions are(1,0,8)->(3,0,1), (0,1,10)->(15,1,0), (0,1,3)->(11,1,1), (1,1,15)->(17,1,0), where triples denote(lo,hi,output)->(source,nextlow,nexthigh). Direct algebra establishes uniqueness; no scalar census was run.

### F09: First retained NG row

The same four consecutive cells produce p=[5,2,8,10], low[0,0,0,0,1], high[0,0,0,1,1]. The last output1 uses the wrapped source10 with both next carries1; the boundary is retained exactly.

### F10: Second retained NG row

The linked cells produce q=[2,11,3,15], low[0,0,1,0,1], high[0,1,0,1,0]. Each later cell consumes the preceding low/high output, so its port data cannot come from a different row.

### F11: Third retained NG row

The linked cells produce r=[1,5,11,17], low[0,0,0,1,1], high[0,0,1,1,0]. The final15 cell forces source17 with low1/high0. All four source coefficients plus both five-entry carry vectors are returned.

### F12: Actual terminal growth

The standalone actual[1,5,11,17] theorem applies actual_predecessor at positive clock. Outer1 contradicts the accepted nongrowth lower bound2; carry boundedness gives totalcarry1. Its width equation is L+1=W, so the same canonical predecessor has width W-1.

### F13: Terminal second/third correlations

Growing head gives source10/low1=1. The second scalar forces4+9a with low2=a. The third forces7+9b with low3=b. All reflected ports a,b,c,t are the same array carries at L-1 through L-4 和 are bounded before scalar use.

### F14: Terminal fourth wrap

Emission17=(x+b)%10+(7+9b+c)%10 with c=(x+t)/10 forces b=0,c=1,x=9,t=1. For b=1 the sum is at most16; for b=0,c=0 it is at most16; b=0,c=1 gives x%10=9, so x<=18 forces9 和 the high quotient forces t=1. The x9+t1 wrap is essential 和 explicitly preserved; lowcarry4 remains0.

### F15: Physical source width at least8

Admissibility reflection excludes L4 by10=9, L5 by4+9a=9, L6 by7=9. At L7 the central source coefficient9 must be even, a contradiction. The positive L>=4 premise exhausts all L<8. No extra binary premise on a is needed in this width lemma.

### F16: Four actual clocks plus width transport

Each of p,q,r is chosen as the actual previous orbit at its exact nested Nat-subtraction clock. Totalcarry0 implies its width equals W; only that width binder is substituted. Positive clocks are renewed from the same canonical row. The standalone terminal theorem is applied to the retained r, yielding s at the fourth nested clock 和 width W-1.

### F17: Full history retention

The final tuple returns all four canonical proofs, all four admissibilities, all four total carries/nextWidth equalities, all four all-column joins, all four prefixes, all low/high carry vectors, every adjacent strict clock, 和 W>=9. Both a=0 和 a=1 remain; Task41's possible later a=0 selection is outside this candidate.

### F18: Claim boundary 和 independent credit

This is a conditional same-orbit frontier, not occurrence of the input prefix, a universal prefix exclusion, a cycle/descent invariant, or P196 resolution. Source/API review is genuine; Lean parsing, compilation, replay, observed axioms 和 native acceptance remain unverified. Author74 和 scalar5/point12 are preserved separately without execution.
