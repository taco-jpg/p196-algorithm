# Unequal-age A/B safe component with arbitrarily many literal tiles

Exact original decimal reverse-and-add edge; **no connection between different k is asserted**.

For every k≥0 define a literal palindrome E of length l=17+16k by reflecting the half

    31020 (10101010)^k 2428

excluding the duplicated final center digit8. There are two source families of true widths l+3 and l+2. The wider follows branch A (FFFG, four clocks); the narrower follows B (FFFGG, five clocks). They have identical actual next checkpoint 1 (11E+1 padded to l+2 places) 0.

The exact literal row forms are given below. Juxtaposition means decimal concatenation, each displayed repeated block has width8 including leading zeros, and k is the same variable in every row.

| A age | literal row |
|---:|---|
|0|1579 (99992002)^k 999951006 (00300003)^k 0055000|
|1|15855 (00220033)^k 00551166 (00220033)^k 0054751|
|2|31600 (00550055)^k 01212321 (00550055)^k 0110602|
|3|522011 (11001100)^k 13355331 (11001100)^k 111215|
|4|1034122 (11111111)^k 26710662 (11111111)^k 221440|

| B age | literal row |
|---:|---|
|0|1428 (95959595)^k 959893 (30303030)^k 303030000|
|1|1429 (26262626)^k 26292729 (26262626)^k 2628241|
|2|2857 (52525252)^k 52585458 (52525252)^k 5257482|
|3|57 (05050505)^k 0505170917 (05050505)^k 0515064|
|4|103102 (01010101)^k 02428242 (01010101)^k 020139|
|5|1034122 (11111111)^k 26710662 (11111111)^k 221440|

Discovery used synchronized exact F inverse carry signs across all three A layers and four B layers, literal pal E and true center. The verified theorem does not rely on the search: each row is directly represented as five padded blocks. With G_k the base-10^8 repunit, 10^(8k)=1+99999999 G_k, each row value is an explicit quadratic polynomial in G_k. Its ordinary numerical reversal is the reverse block order with each repeated motif reversed. The next-row polynomial is exactly the sum of the two polynomials. Strict coefficientwise inequalities certify nonpalindromicity of every row (B age4 uses the opposite inequality); positive leading caps and bounded blocks certify true width.

At k=0, the two actual source integers are 15799999510060055000 and 1428959893303030000, with common checkpoint 103412226710662221440.

## Verified source and scope

- `AdaptiveABAlias.lean`, exact blob `f99fa621b950820c4653b302d71914cacf6aa00d`.
- Independent strict Lean 4.19.0 and official lean4checker both passed. Four printed endpoints `common_future`, `common_safe`, `true_widths`, `component` use only propext and Quot.sound.
- Original numeric operation, exact true widths 20+16k, 19+16k, 21+16k for A source, B source, common checkpoint; original SafeComponent relation.
- Compile with the original Lean dependency path, `CompressedRankBridge` from ../compressed-rank-relay, and `WholeAdaptiveK` from this directory.
- No sorry/admit/native_decide.

This gives two different-width, different-age representatives in the same safe component for every k. The construction does not imply those components for different k coincide and does not provide an infinite decimal Lychrel orbit.
