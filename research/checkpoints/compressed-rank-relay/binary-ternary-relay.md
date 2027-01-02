# Binary-to-ternary separated relay (finite)
Let a,b≥6, m=2a+b, H=10^(m−1), X=10^(a−2), R=10^b, U_r=(10^r−1)/9. All widths below are literal, and all five rows nonpalindromic. Original n↦n+rev(n), not a virtual operation.

N0=99(10^(m−1)+10^(a−1)U_b)=99H+110X(R−1).
N1=99(H+1)+10010X(R−1).
N2=198(H+1)+20009X(R−1).
Np=198(H+1)+120010X(R−1).
N3=1089(H+1)+219989X(R−1).

N0/99 is literal binary 1, a zeros, b ones, a−1 zeros. Np/99 is literal ternary 2, a−3 zeros, 121, b−3 twos, 101, a−2 zeros, 2. These have m digits. Actual safe edge: N0→N1→N2→N3, Np→N3, widths m+1,m+1,m+2,m+3 and Np m+2. Thus original calendar first F (no growth), next G (one growth), then G. This is a genuine finite width+1 safe-component bridge, not a recurrence.

## Exact reversal
For C positive with c=digits(C)≤b, the separated run C(R−1) is literal (C−1)|9^(b−c)|(10^c−C). Its actual padded reverse has run amplitude Φ_c(C)=10^c−rev_c(C−1). The five words have enough nonnegative zero gaps under a≥6,b≥6. Reversed inner amplitudes and offsets are:

- N0: C=11, forward offset a−1, reverse Φ=99 at a; outer high99 at m−1, reverse low99.
- N1: C=1001, forward offset a−1, reverse Φ=9999 at a−2; both outer 99.
- N2: C=20009, forward offset a−2, reverse Φ=19998 at a−1; outer 198 reverses891.
- Np: C=12001, forward offset a−1, reverse Φ=99979 at a−2; outer 198 reverses891.
- N3 outer 1089 at both ends, reverse 9801; inner C=219989 at offset a−2. The actual width m+3 follows from four-digit leading1089.
Hence all three step equations and common-next hold. N0,N2,Np,N3 are nonpal by unequal outer reversal, N1 by unequal inner coefficients 10010 vs9999.

For ternary quotient, its interior bracket is 101+1000·(2U_(b−3))+121R, times 10^(a−1). Multiplying by99 yields 12001·10^(a−1)(R−1); the outside twos yield198(H+1). This is true for every b≥6, no parity restriction. For W1 binary-pal quotient, write N1/99=(1+10^(a−1))(1+10^(a+b))+10^(a+1)U_(b−2); multiplying by99 yields the formula above.

No direct reentry to a binary99 source at N2 in this exact family: for width m+2 and head9 a literal binary candidate must be drop case length m+1. In full padded normalization of (x²−1)B with borrow b_i, same-next coefficient equation xB+W−B* = x+x²+x^m+x^(m+1)+(2x^(a+3)−x^(a−1))U_b has h=-1 on first four inner cells, mirrored h=2. These force e_(i−1)=0 and b_i=1 on the negative cells. At first i=a−1, previous mirrored h pair zero forces b_(i−1)=0; next negative h forces e_i=0, so actual b_i=0, contradiction. This is a scoped exact binary obstruction only, not exclusion of future roles or general ternary aliases.

Lean source `BinaryTernaryRelay.lean` uses the original reverse10/step, the verified runWord and shell adapters, and Full width bounds. Verified exact source blob b01a2f4f03b87c8a5189eda7ca5a8f971f2d87e7: independent strict Lean 4.19 and official kernel replay PASS for all five printed endpoints, depending only on propext and Quot.sound. The JS exact checker passed 56 cases, 224 original clocks and 2,525 true folded columns. No proof of infinite orbit.
