# Symbolic arbitrary-width Q completion — UNCOMPILED

The paired input is [11,2,7] ++ replicate(k+1,9) ++ [10] ++ replicate(k+1,9) ++ [7,2,11], width2k+9. Its proposed successive full paired words are:
- [2,4,9,17] ++ replicate(k,9) ++ [0,0] ++ replicate(k,9) ++ [17,9,4,2].
- [4,9,9,14] ++ replicate(k,9) ++ [1,1] ++ replicate(k,9) ++ [14,9,9,4].
- [9,9,9,8] ++ replicate(k,9) ++ [3,3] ++ replicate(k,9) ++ [8,9,9,9].

Their carry endpoints are1,0,0,0. The last paired word is low everywhere, hence its next actual number is a palindrome. Earlier nonpalindromes follow from the accepted exact bad-word criterion; the initial outer sum11 is odd, so the initial digits cannot be symmetric.

The source proves these symbolic profiles using linear arithmetic plus explicit carry induction. It reuses accepted representation_next, valid_word_realizable, step_palindrome_iff, carry_congr_upto 和 representedBy_next_not_palindrome. The public endpoint supplies SAME canonical witnesses for actual times0,1,2,3, the1000 endpoint carries, nonpalindromes at0..3, 和 palindrome at4. No assumed clock or palindrome is a premise.

This source is UNCOMPILED. All proof scripts are present; no sorry, admit or new axiom. No native process has been launched for this module. Possible elaboration/proof-performance issues require original strict compile, official SAME-object replay 和 complete imported type/axiom audit.

No general modulo11 assertion is included. For even runs the paired arithmetic suggests divisibility11, but that is not formalized here. The accepted explicit15-digit witness at4e23ef4a separately includes modulo11.

Existing CarryWordTermination.every_positive_integer_has_fast_same_carry_representative was inspected: it preserves an initial carry word 和 gives an upper bound4; it does not preserve this fixed coefficient prefix or assert the exact1000 clock/first hit4. This draft addresses that more specific obstruction. Neither result establishes reachability from196.
