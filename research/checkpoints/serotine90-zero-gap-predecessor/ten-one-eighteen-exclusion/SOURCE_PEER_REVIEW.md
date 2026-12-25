# Independent source/API review: actual prefix 10, 1, 18

Status: SOURCE-ONLY PASS. This is not native acceptance.

## Exact objects

- Reviewed source: be2c8f0ab9e5c1969882fe4f3014ea721692a2b1.
- Module: P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion.
- Sole import and API authority: P196.Foundations.LychrelDigitSums, blob 8a865176625283648a8a20dd2411ed77670eb0a2.
- Exactly one declared audit: ten_one_eighteen_not_next_columns.
- The source was fetched completely; no source edits, proof execution, native replay, payload acquisition or ref action occurred.

## Scope

For one actual source a and width L, Admissible L a, 3 <= L, and actual nextColumns outputs 10 and 1 at positions 0 and 1 imply output 2 is not 18. Both terminal carry cases are handled. There is no existence, orbit, predecessor-width, palindrome, independent-inlet or first-hit hypothesis or conclusion.

## Completed checks

1. The three low recurrence equations are definitionally the DecimalDigits.carry recurrences, with carry a 0 = 0.
2. carry_bounded is applied to the exact admissibility coefficient bound, at all low/terminal/reflected cuts used.
3. The terminal split is exhaustive because the SAME actual terminal carry is a natural number at most one.
4. The two backward equations are exactly folded_carry_transition at positions 0 and 1. The substitutions L-1-1=L-2 and L-1-2=L-3 are valid at the included L=3 boundary.
5. The nongrowth outer equation retains both actual low and reflected contributions. It forces a0=5, low cut1=0 and reflected cut L-1=0.
6. The nongrowth second equation consequently forces a1=0, low cut2=0 and reflected cut L-2=1.
7. The nongrowth third contradiction is exact: a2<10 would make 28=2*a2+h with right side at most 19; a2>=10 would make 38=2*a2+h with right side at most 37. This is the source's small linear/division Omega lemma, not an independently supplied inlet.
8. The growth outer equation is the public next_column_overflow_outer and forces a0=9, low cut1=0, reflected cut L-1=1.
9. At position1 the growth equation retains L-1+1=L, yielding 1+10*(low cut2+1)=a1+10. The actual backward quotient eliminates the a1=1 alternative, leaving a1=11 and low cut2=1.
10. At position2 the reflected outgoing cut is L-2+1=L-1, not L-2. The exact equation is 18+10*(low cut3+1)=a2+11+1+carry a(L-2). Together with low cut3=(a2+1)/10 and a2<=18, it is contradictory.
11. The arguments to all six private scalar lemmas have the exact order and actual quotient/emission types in the public consumer. The simp normalizations preserve natural-number addition order and all constant multipliers.
12. The public statement and single audit are consistent with the module namespace. No table, inverse search, native_decide, sorry, admit or custom axiom is introduced.

No actionable source/API blocker was found.

## Relevance and limits

The earlier illustrative odd-family base beginning 10,1,18 cannot itself be the complete successor of another admissible row of width at least three, if this theorem is later accepted. That does not invalidate its already specified five downstream transitions. Root supplied a distinct odd-family base beginning 10,10,18 in blob 35cf5e60b685ea3ebfcd1a26467150ce72920c6f; this review does not assert an additional predecessor for that alternative. The even-family base begins 10,1,9 and is outside this three-coefficient exclusion.
