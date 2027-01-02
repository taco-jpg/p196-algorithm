# Derivative-source Pal7 to Pal5 exact FG role

This is a finite, two-clock safe bridge from an already described coalescent Pal7 role to a different Pal5 role. It is not a recurrence.

For a,t>=0 define literal palindromes by their high-first half words:

    H7 = 7269 9^a 6255489 9^t
    P7 = H7 reverse(H7)
    H5 = 5982 9^a 2861067 9^t
    P5 = H5 9 reverse(H5).

The actual original reverse-add identities are

    10 P7 -> W8 -> W9,
    f(W9) = f(10 P5) = 11 P5,

where the physical digits of the two intermediate numerals are

    W8 = 7996 9^a 5881038 9^(2t+1) 8300796 9^a 5897
    W9 = 15982 9^a 2851077 9^(2t+1) 6602682 9^a 2894.

W8 has the same true width as 10 P7, W9 one more digit, and 10 P5 the true width of W9. All four displayed nonpalindrome guards are certified. This contains both center parities exactly, rather than treating a folded center as an ordinary pair.

For the companion derivative-source family with one active run, j>=6, even h>=8, a=j-5 and t=(h-8)/2, m=2j+h+1, S=10^j(10^h-1)/9, the existing safe N7 literal source
1727*10^m -5291*10^(m-j)+1391841*S/10+176*10^(j-1)-374
has the same raw folded row as 10 P7. This companion identification is independently checked in the included BigInt regression; the Lean module directly proves the Pal7-to-Pal5 role for all a,t (even a=0). It does not assume an infinite trajectory of N7.

Exact Lean blob bc8827c2f41871f2e1b25b1dd4fbe993cb0a4757 independently passed Lean 4.19.0 with warnings as errors and official lean4checker. All three printed endpoints use only propext and Quot.sound. Proof method is exact ordinary decimal block reversal, generic additive polynomial balance of four caps and three 9 stocks, and original step. No sorry/admit/native_decide. BigInt regression: 30 independent N7 cases, 3264 actual width columns across the two clocks, all literal safety and same-next checks passed.

No compatible reciprocal role or actual unbounded component has been established.
