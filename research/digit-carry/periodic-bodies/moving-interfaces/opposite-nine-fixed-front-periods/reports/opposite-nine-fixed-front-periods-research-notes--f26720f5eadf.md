# Persistent Opp9 fixed front: temporal-cycle reduction and exact periods 1–6 exclusion

2027-01-01 Pacific. Paper reduction plus executed finite graph closure. No existence proof, no Lean kernel check.

## Global reduction

Assume the original positive decimal orbit has a persistent separated opposite-port 9 gap, long enough that its right front of the left stock and both adjacent 9s satisfy the checkpoint's local rules throughout, and finitely many nonretreat flats. The autonomous-head budget in ../opp9-stack-head-budget-20261231/README.md gives an eventually strict GF calendar and exactly one retreat at every F. At macro boundaries the front position is then constant. Every returning tip must have normalized coefficient 4: an F pop requires tip 4 (the opposite high incoming bit 1 and low incoming bit 0 in normalized orientation); G sends normalized tip x to 8-x, so the preceding macro boundary also has tip 4. For the returning F to leave another normalized 4, its predecessor must be 2 or 7 with low-in zero: a strict high predecessor would force low-in 1 into the popped tip, and a 9 predecessor with low-in 0 emits 18. The G image of the normalized penultimate coefficient cannot be 2, by the exact checkpoint formulas (ranges 6..14, 5..13, 4..5). Hence the predecessor at G output in normalized coordinates is 7 and its actual F output is 14. The G normalization complements the original tip orientation, and this F output complements it again. Consequently the macro-boundary orientation is constant.

The finite prefix q_0,...,q_{k-1} ending at the tip, together with the fixed gap orientation, determines its next macro prefix: for G use the known incoming descending bit at the tip cut, and for F use the opposite descending bit at the first former gap cell after G. The first former gap cell is the newly advanced tip, and its F output is 9. This is deterministic, independent of the farther true center, provided the persistent-gap hypothesis holds. Therefore the fixed finite prefix must eventually become temporally periodic, even when the complete physical orbit grows without bound. This is a reduction, not a claim that a compatible prefix alone suffices for an actual orbit; the right stock and true center must still sustain the gap and safety.

## Exact cyclic strip graph

At a spatial cut let (a,b,c,d,p) denote ascending G input, descending G output, ascending F input, descending F output, and the previous G high digit, respectively. For each ordinary source q in 0..18 and descending input bits h,j, the exact transition is

    floor((q+h)/10) = b
    r = (q+a) mod 10 + p
    floor((r+j)/10) = d
    y = (r+c) mod 10 + (r+j) mod 10
    next = (floor((q+a)/10), h, floor((r+c)/10), j, (q+h) mod 10).

Here r is the actual G intermediate folded coefficient and y is the next GF macro source coefficient. The exterior start cut is (0,1,0,0,1) at every time, from true growth followed by true no-growth. At the cut immediately AFTER the fixed source tip the end state is either (0,1,1,1,5) for actual tip 4, or (1,0,0,0,4) for actual tip 14. Indeed for tip 4 the next source nine emits low digit 9 and the tip emits high digit 5, so its G coefficient is 14; the returning F makes that 14 into 9 using ascending bit 1 and descending bit 0, hence its descending output is 1. The complementary case has intermediate 4 and opposite bits. Both end states are constant over macro time.

For a putative T-periodic prefix, take the direct product of T cut states and retain transitions precisely when y_t=q_(t+1 mod T). A finite periodic prefix necessarily gives a path from the uniform exterior cut to the uniform tip cut. Conversely the path describes exact left-prefix carries and temporal compatibility, not right-center realizability. Thus absence of a path rigorously excludes that periodic prefix at ANY finite width. Reverse BFS terminates on finite tuples; it enumerates all incoming edges via the temporal equality, not a bounded cap length. The attached C++17 program uses base-160 cut encodings and base-19 column labels; T<=8 fits uint64_t. Both tip orientations were checked independently.

## Executed closure

T (GF macros) | reachable reverse cut tuples, tip4 | tip14
---|---:|---:
1 | 15 | 15
2 | 53 | 53
3 | 1905 | 1905
4 | 5077 | 5077
5 | 11280 | 11280
6 | 306605 | 306605

All twelve closures completed without reaching the exterior. Thus any persistent-gap finite-nonretreat trajectory must eventually have left-prefix temporal minimal period at least 7 GF macros (14 physical clocks). If the independent earlier three-coefficient head period-4 projection is subsequently certified, the minimum permitted period becomes 8 GF macros. This exclusion does NOT rule out arbitrary larger periods, variable calendars, or gap renewal via contact.

A reverse 8-macro run reached its explicit 3,000,000 tuple limit before closure; an additional bidirectional 8-macro attempt timed out (last completed layer: 3,361,521 forward and 1,636,517 reverse tuples). Neither is an exclusion. The next constructive target is an actual meeting path for T>=8 and an independently replenishing true-center stock; no complete physical seed has been obtained.

Executed command: g++ -O3 certificate.cpp -o opp; for t in 1 2 3 4 5 6; do ./opp $t; ./opp $t flip; done
Status: exact local arithmetic and exhaustive finite-state numerical closure, with paper justification of arbitrary-width scope; not a Lean theorem. No altered reverse-add definitions.
