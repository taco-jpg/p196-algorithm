# Quotient11 extra-digit palette transfer loses five stock cells

**Scope:** Exact original arithmetic for arbitrary a,b>=5 and positive n0=11K0 with K0=9 7^a 8^b 7^a 9. All seven actual rows through six clocks nonpalindromic. The quotient experiences the actual extra top product digit during its first two phases. The initial 7/8 palette returns at the sixth clock, but each stock loses five cells and new guard words differ. No recurrence, no Lychrel proof, no Lean claim, no horizon beyond this macro.

## Faithful mixed-width quotient

For L-digit K with low-to-high digits d_i, define c_0=0 and c_(i+1)=[d_i+d_(i-1)+c_i>=10], d_(-1)=0, and C=sum_{j=1}^L c_j 10^(L-j). The product 11K has width L+1 when d_(L-1)+c_L<=9, and L+2 when it equals10. Reversal of its actual multiplication digit equations in the two cases gives, respectively,

    rev(11K) = 11 rev(K) - 99 C,
    rev(11K) = 110 rev(K) - 990 C - 99.

In the second case the extra final multiplication carry is1 and is included in the last -99. Therefore the actual quotient evolves by

    K' = K + rev(K) - 9 C               (width L+1 product),
    K' = K + 10 rev(K) - 90 C - 9      (width L+2 product).

These are ordinary reverse-add and actual integer reversal, including padded-reversal leading zeros that do not affect the numeric value. The branch is determined by actual carries.

The L+2 two-clock pal return has a simple exact form. For pal K leading9, with second digit a0<=8 and all adjacent sums>=14, put S_i=d_(i-1)+d_i-9, read as the palindrome of L-1 adjacent sums. All S_i>=5. At first multiplication the low pair misses one inward carry, so 11K-10^L has form 9 S_without_last (S_last-1) 9. Thus the true first quotient is exactly 9 S 0. Its multiplication carries are c1=c2=0 and remaining c_j=1, with the extra top carry. Hence K''=8*10^L+110 S+91. The symmetric endpoint carry adjustment yields the PAL quotient

    K'' = 1 (a0-1) T (a0-1) 1,

where T is the palindrome of adjacent S_i sums minus9. For interior d_i=7+x_i, x_i in {0,1}, this bulk transform is exactly 1+x_prev+2x_i+x_next. This includes the true width changes, not just an infinite body stencil. The intermediate quotient 9 S 0 is not itself pal.

## Exact chosen macro

Juxtaposition is concatenation; powers denote repeated digits:

    K0 = 9 7^a 8^b 7^a 9
    K1 = 97 5^(a-1) 6 7^(b-1) 6 5^(a-1) 70
    K2 = 163 1^(a-2) 24 5^(b-2) 42 1^(a-2) 361
    K3 = 326 2^(a-2) 490 1^(b-4) 094 2^(a-2) 722
    K4 = 553 4^(a-2) 881 2^(b-4) 179 4^(a-3) 5345
    K5 = 10969 8^(a-2) 62 4^(b-4) 3579 8^(a-4) 9691
    K6 = 20668 7^(a-5) 86496 8^(b-5) 69468 7^(a-5) 86602.

Multiplication product width offsets are exactly 2,2,1,1,1,1,1. Actual n widths have calendar G,F,F,F,G,F, growth+2. K0 and K1 products start1 and units9 or0; K3 starts3 and units2; K4 starts6 and units5. K2 and K6 are pal quotients in the L+1 product branch with nonzero multiply carries, so their n cannot be pal by the formula. K5 product's high second digit is2 (prefix10969 forces carry at 6+9, then 9+0+1, then 0+1+1=2), while low second digit is0 (suffix91 forces 9+1=10). Thus all actual n are nonpal, with no surrogate safety predicate.

## Symbolic certificate

Companion [quotient11-extra-digit-palette-loss.js](quotient11-extra-digit-palette-loss.js), exact blob `0ca1b877b059a4c3549c6197425f6a5ef0ce2c63`, performs the same exact run-length Laurent polynomial verification as [the single-extra-digit macro](quotient11-six-clock-palette-loss.md), now with true mixed multiplication offsets and the exact extra-carry constant. Domains a=5,6,>=7 and b=5,6,>=7 are a logical partition to handle zero/one-length run boundaries, not a finite parameter scan. Internal constant-digit multiplication runs settle at their first same-digit pair; true branch and width are verified on each domain. Each of the six quotient polynomial identities is checked by clearing denominator9 and grouping exact powers of X=10^a,Y=10^b. All 54 identities passed; the code also checks the actual safety conditions and two literal traces.

K6 is again pal, but the 7 and 8 stock lengths have lost five, and the outer/internal guards have grown. This single finite role transfer is not a nondepleting renewal. Do not infer a second iteration of the same six clocks.
