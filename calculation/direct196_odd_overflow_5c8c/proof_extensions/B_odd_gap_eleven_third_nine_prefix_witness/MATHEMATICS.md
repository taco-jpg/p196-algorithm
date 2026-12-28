# A third inverse with a positive initial nine loop

This source retains one complete second word and constructs a complete third inverse for every pair of natural numbers j and k. It uses the existing original Local, Center, OddPath and CanonicalOddFiber predicates.

Set m = j + k + 5. The second half is

`F = [2,17,14] ++ 9^(j+k+3) ++ [4,7,12,12]`,

with centre 4. The third half is

`G = [1,8,17] ++ 9^(j+1) ++ [4,4] ++ 9^k ++ [12,3,6,6]`,

with centre 2. Each complete word is the half, its stated centre, and the reversed half. Both half lengths are j+k+10, so their common width is 2m+11. The true centre is at m+5, and the coefficient immediately before it is 12 in F and 6 in G.

## Original path and the two loops

The output prefix 2,17,14 has source inputs 1,8,17 and states 0 -> 0 -> 1 -> 2. While the output is 9, state2 can loop with source input9. The source uses j+1 such loops, then source4 switches state2 to state0 and another source4 switches state0 to state1. State1 then loops k times on output9 with source9. The output suffix 4,7,12,12 has source inputs12,3,6,6 and states1 -> 2 -> 0 -> 0 -> 0. The terminal condition is the original Center 2 state0 source2.

There are ten distinct supplied Local records and twelve syntactic Local proof occurrences. The duplicated suffix12 step and the duplicated pre-switch loop are recorded separately. The arithmetic records verify only these supplied finite labels. There is no sampled-parameter census or enumeration.

The state1 suffix proof is copied byte-for-byte from the prior centre2 witness, including its induction. The new induction on j adds the positive state2 block. Its explicit successor arithmetic rewrites (j+1)+k+3 as (j+k+3)+1; the base exposes three output9 columns and source9,4,4.

## Full-word semantics and exact join

The existing second_centre_four theorem at parameter j+k+3 proves that the complete F word is a CanonicalOddFiber over firstInverseHalf m with normalized target centre5. The new OddPath starts at the original initial state0. The existing oddPath_iff_actual and canonicalOdd_of_encoding yield a CanonicalOddFiber for the complete G word over exactly the same F half with normalized target centre2. Thus the second word in both claims is literally identical.

The third conjunct explicitly proves that the complete G word has coefficient9 at index3. The positive pre-switch block is what guarantees this. The two theorem types retain the complete arrays, rather than only a prefix or centre.

## Scope and the existing actual-history restriction

The earlier zero-pre-loop witness has coefficient4 at index3. The retained BFourthActual and BFifthActual interfaces motivate replacing it with9 in an actual late history. The latter theorem has actual196 and time>=101 hypotheses; those hypotheses are not generalized away here.

This source is a complete canonical coefficient-word existence statement. It does not assert actual196 membership, a fourth or fifth predecessor, or a classification of every third inverse. Source parameter j counts loops beyond the first: a proposed later specialization with one pre-switch loop and k=2r+2 is j=0 here, giving m=2r+7. The growing-row continuation is a separate obligation.

Compilation and independent review remain pending. No old supplier is modified or replayed.
