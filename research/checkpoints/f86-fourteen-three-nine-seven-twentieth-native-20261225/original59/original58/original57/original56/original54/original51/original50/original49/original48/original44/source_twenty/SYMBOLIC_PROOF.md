# Symbolic Eleventh33 to twenty-row support

This new source is uncompiled. It imports only the genuinely accepted Eleventh33 module. Its original seventeen external binders, fourteen telescope premises, and five branch implications are retained exactly. The source does not add an age, width, predecessor, carry, or actual-word-existence premise.

## SAME growing and nongrowing rows

Write U = columnSum d L, B = nextColumns (Q U L) L, W = L + 1, C = nextColumns B W, and D = nextColumns C W. Every carry below belongs to these actual rows. The accepted source supplies the thirty-three tuple cover for (U10,Q9,Q10,carry Q (L-10)). The retained SAME-history prefix proof gives B8 = 0, B9 = Q9, and B10 = Q10 % 10 + Q9 + carry Q (L-10). Every old literal tuple gives B10 <= 14.

The width 11 <= L is derived from the old 10 <= L and actual symmetry: L = 10 would equate U0 = 1 with U9 = 17. The original canonical growth and three nongrowth premises, together with the original terminal palindrome, supply D9 <= 9 through canonical_three_nongrowth_small. No finite survivor is promoted to an actual word.

## Conditional carry argument

Assume Q9 = 4. B8 = 0 gives carry B 9 = 0. The actual emission at 8 gives C8 <= 2, hence carry C 9 = 0. Put p = carry B (W-10) and c = carry C (W-10). Then C9 = 8+p, and the actual D9 emission plus D9 <= 9 forces p = c = 1 and C9 = D9 = 9.

Put x = B10, a = carry B (W-11), and b = carry C (W-11). Actual reflected recurrences give (x+a)/10 = 1 and (C10+b)/10 = 1. The actual low B10 carry is zero, so C10 = x%10 + (x+a)%10. With x <= 14 and a,b <= 1, the isolated scalar lemma gives x in {9,14}, a = b = 1, and C10 = 9. The low C10 carry is zero, so the actual final emission also gives D10 = 9.

Only (17,4,5,0), (17,4,9,1), and (18,4,14,1) remain in the Q9 = 4 part of the accepted list. Its seventeen Q9 = 1 or Q9 = 2 rows remain unchanged. The closed list filter in Lean merely joins this symbolic condition to the already proved literal list; no old finite model or native proof is rerun.

## Scope

The new endpoint proves the literal twenty-row cover and the stronger conditional plateau statement: B10 is 9 or 14, all four reflected cuts at W-10/W-11 equal one, and C9,C10,D9,D10 all equal nine. It preserves the old U10 != 15 and conditional cut fact. It does not settle the 196 problem or assert reachability, a global contradiction, compilation, or native acceptance.

The 10,865-byte prefix implementation copied from the accepted source is new uncompiled text in this module. Its exact origin and byte identity are recorded separately. Complete accepted-input closure metadata is being completed after this early source freeze.
