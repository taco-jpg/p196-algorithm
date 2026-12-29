# N1123 fifth-column upper bound

Status: SOURCE_ONLY_AUTHOR_REVIEWED_NOT_COMPILED. No Lean process was launched for this package. The author comparison passed 120 source/API/exact-arithmetic checks once, with no failed comparison or source correction after the first construction.

## Mathematical contract

For an admissible symmetric predecessor q of width N >= 5, if its next folded columns begin [1,1,2,3], the fifth next column is at most 11. The proof keeps the reflected carry at index 4 free. The inherited first-three-column classification gives two third-column phases. The new fourth-column balance gives q3 = 1 + 9 carry4 and back3 = carry4. The fifth-column balance and digit equation imply y = z + 1 + back4 - carry4, where z <= 9 and back4 <= 1. The resulting bound is 11.

The canonical full12 endpoint uses the SAME supplied predecessor and current canonical rows, with positive seed, t >= 1 and current width >= 6. It returns predecessor width >= 5, growth, width+1, nextWidth equality, the entire bounded transition map and the fifth-column bound. It does not identify irrelevant infinite tails or resample either canonical witness.

## Corrected proposal

The earlier proposed bound 10 was withdrawn before any Lean source construction or native attempt. The reflected digit uses q3 + back4, not q3 + back3. The fixed admissible candidate [10,0,2,1,9,10,9,1,2,0,10] gives next prefix [1,1,2,3,11] by direct integer evaluation. The source contains the complete explicit admissibility and counterexample theorem, but its Lean elaboration/kernel check remains pending.

## Reuse and boundaries

Eleven private declarations are copied literally from a84482c676a766243dc33c533b774f435ab010f4. Their exact old bodies and provenance are retained in INPUT.json. The focused comparison checks identity, without re-executing old prefix classifiers. The sole import is the existing PrefixObstruction provider; Foundation and Prefix provider bodies are pinned in AUTHOR_INPUT.json.

No inverse computation, rank computation, old classifier comparison or native replay occurred. There is no MLow consumer in this module. Root's later report that exact MLow has completed verification is recorded additively in AUTHOR_BINDING.json; a late MLow consumer must keep t >= 2 and the SAME predecessor rows.

## Public endpoints

- one_one_two_three_next_fifth_le_eleven: full5.
- canonical_one_one_two_three_fifth_le_eleven: full12.
- one_one_two_three_fifth_ten_counterexample: full0.

The imported audit contains all three full literal types, all seventeen supplied arguments, and all three axiom queries.
