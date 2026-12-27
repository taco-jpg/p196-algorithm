# Eighteenth continuation on the same history

This source retains the full Seventeenth endpoint, including its original seventeen arguments, fourteen proof premises, and five conclusion implications. Its additional conclusion is conditional on U10 = 14, U14 = 3, U15 = 9. No model or native proof process was run. The source remains uncompiled.

## The actual incoming witness

The copied `actual_incoming_three_seed` obtains one canonical predecessor P from EightContinuation. Its P0, P1, P14 and both carry orientations are used on that same witness. The copied `incoming_nine_bound` supplies W ≥ 19, P15 = 9 and P16 = 8. The current Seventeenth conclusion gives U17 = 10.

The growing emission at17 and the reflected recurrence at17 force P17 ∈ {2,11}. The next delayed digit is consequently at least1, so U18 ≥ 1. In the U18 = 1 case, the same emission forces P17 = 11, P18 = 9 and carry P(W−18) = carry P(W−19) = 0. If W = 19, symmetry gives P17 = P1 = 6, contradicting P17 = 11. Thus W ≥ 20 and L = W+1 ≥ 21 before the proof uses the growing emission at19. That emission gives U19 ≥ 9.

## Actual nongrowing columns

Seventeenth fixes U17/T17/R17 = 10/1/3. The earlier U16/T16/R16 = 18/17/14 and admissible carry bounds give low carries at18 equal to1/0/0. Write a,b,c for the actual reflected U/T/R carries at L−19 and x,v,w,q for U18,T18,R18,Q18. The actual equations are

* 0 = (x+a)/10 and v = (x+1)%10 + (x+a)%10;
* 0 = (v+b)/10 and w = v%10 + (v+b)%10;
* Q17−7 = (w+c)/10 and q = w%10 + (w+c)%10.

All a,b,c are the actual row carries, each bounded by1. The proof does not join independent support marginals.

## Future B/C/D restrictions

Use N = L+1, B = nextColumns Q L and C = nextColumns B N. The exact copied canonical bridge gives admissibility of B, admissibility of C follows from actual nongrowth, and the original third nongrowth plus palindrome hypotheses give D(j) ≤ 9. The copied zero-pair and sixteenth lemmas give low B17 = low C17 = 0 on those same rows.

Because Q16 = 9, low Q17 = 0 and reflected Q(L−17) = 0, B17 = Q17+9. If e is the actual B carry at N−18, then C17+2 = 2Q17+e. Both low B18 and low C18 equal1.

For Q17 = 8, D17 = 8+2e+carry C(N−18) ≤ 9 forces e = 0. The reflected B recurrence at18 and Q's actual growing emission restrict Q18 to0,1,10. The zero alternative gives B18 = 8 and C18 ∈ {17,18}, forcing D18 ≥ 15. Thus Q18 = 1 or10. Substituting into the nongrowing equations gives exactly (U18,T18,R18,Q18) = (2,5,10,1) or (3,7,15,10).

For Q17 = 7, Q18 = 14 or15 gives B18 = 12 or13, then C18 lies respectively in {5,6} or {7,8}; in either case D18 exceeds9. These two Q18 values are excluded without any enumeration.

## Joining the predecessor in the Q17 = 7 branch

The nongrowing equations and U18 ≥ 1 force x = 1, v = 3+a, w = 6+2a+b, q = 12+4a+2b+c. Suppose a = 0. The preceding future exclusions force b = 0, since b = 1 would give q = 14 or15. The same incoming witness supplies U19 ≥ 9 and L ≥ 21. The reflected U recurrence with a = 0 then forces U19 = 9 and the next reflected U bit0. The low U carry at19 is0, so actual nongrowth gives T19 = 18, contradicting reflected T carry b = 0. Therefore a = 1.

The surviving branch has U18 = 1, T18 = 4, R18 ∈ {8,9}, Q18 ∈ {16,17,18}, reflected U(L−19) = 1, and U19 ≥ 9. This is a conditional restriction; it does not exclude the entire U15 = 9 branch.

## Exact provenance and limits of this packet

Thirty private declarations are byte-exact copies from3d760 and remain new proof text in this module. Their full spans and provider offsets are recorded. The actual imported public API is the full Seventeenth theorem, independently reviewed atff53. The historical54 accepted descriptors remain exact; four dependencies are source-only in this freeze. No later generic or ThreeZeroCut admission is inferred from a reported successful run. The prior a42 review copy with one extra terminal LF is preserved and explicitly distinguished from its genuine original.

The author DATA checker checks text identities, exact types, copies, API spans, graph records and publication maps. It does not execute Lean or certify a compiled theorem. Native acceptance remains absent.
