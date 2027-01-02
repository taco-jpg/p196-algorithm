# Adjacent-rank skew aliases and exact factor reembedding

**Scope:** finite constructive decimal arithmetic, not a Lychrel existence proof. There are two different genuine positive integers, with factors at exponents m and m+1, with exactly the same reverse-and-add successor. That common successor has a factor at exponent m+2. The negative-sign branch retains the latter factor for three further safe actual clocks, then loses it. No all-time return is proved.

## Exact arbitrary-width decimal quotient identity

Let Q=10^m and let H have true width d. Set N=(Q−1)(H+1). For little-endian H digits h_i, extended by zero, the signed coefficients of N are

    s_i = h_(i−m) − h_i + 9·[i<m],  0≤i<d+m.

They lie in [−9,9]. Normalize with b_0=0, b_(i+1)=[s_i−b_i<0], and digits s_i−b_i+10 b_(i+1). If N has true width d+m, direct reversal of the signed digits and the borrow correction gives

    W = sum_(1≤i<d+m) b_i 10^(d+m−1−i)
    R(N) = (Q−1)(10^d−R(H)) + 99W
    N+R(N) = (Q−1)(10^d+1+H−R(H)) + 99W.

R is ordinary unpadded decimal reversal. No changed operation or extra premise at the final seed is used.

## Explicit source and alias, all odd m≥5

Set Q=10^m, S=100Q, d=3m+8, L=d+m=4m+8, j=(m+5)/2, Z=±10^j(S−1), and T_n=(10^n−1)/9.

Construct H of width d and K of width d−1. All indices below are little-endian.

* H baseline: digit 5 at even positions and 8 at odd positions; it is palindromic because d is odd.
* K baseline: digit 1+2 floor(i/(m+1)) at even position i; at odd position use its reflected even position. It is palindromic because d−1 is even.
* The signed coefficients D_i of T_(m+1) Z and D'_i of T_m Z consist of two disjoint opposite-sign bands of width m+1 or m. They have reflection antisymmetry in widths d and d−1. Add max(D_i,0) to the H baseline and max(D'_i,0) to the K baseline.

Thus every digit remains in 1..9. The skew coefficients have magnitude at most 1. H's stride-m comparisons strictly alternate (its two parity baselines differ by 3, and m is odd). K's even lane increases by 2 along stride m+1 while its odd lane decreases by 2; the skew correction preserves strict comparisons. The true last boundary clears the borrow in both. The exact borrow tapes alternate on their respective active intervals, and their reversed values satisfy

    99W = 10^d−Q
    99W_* = 10^(d−1)−10Q
    99(W−W_*) = 9(10^(d−1)+Q).

Also, by construction,

    H−R(H) = T_(m+1) Z
    K−R(K) = T_m Z.

The two actual positive integers are

    N=(Q−1)(H+1),    N_*=(10Q−1)(K+1).

Both have true width L, with leading/units digit pairs 5/4 and 1/8 respectively; neither is palindromic. Substitution into the exact reversal identity proves that their same actual successor is

    M = N+R(N) = N_*+R(N_*)
      = 10^L−1 + (Q−1)(10Q−1) Z / 9.

As L=4(m+2) and Z is a multiple of S−1, M is divisible by S−1. The new quotient minus one is

    H_new = M/(S−1)−1
          = S^3+S^2+S ±10^j (Q−1)(10Q−1)/9.

M for the positive sign starts with 1 and ends with 9, hence is nonpalindromic and has width L+1. For the negative sign, let C=(Q−1)(10Q−1)(100Q−1)/9. Its exact base-Q blocks are

    111 | (T_m−124) | (7 T_m+13) | T_m

with the last three blocks padded to m digits. Thus C has width 3m+3, starts with m−1 copies of 1 followed by 0, and ends with m copies of 1. Since 10^j C padded to width L has exactly j leading and j trailing zeros, it is not a palindrome in that width. M=10^L−1−10^j C is its digitwise complement, also nonpalindromic, of true width L.

## Subsequent exact factor retention and loss

Let X=10^((m−1)/2), so Q=10X^2, S=1000X^2, and 10^j=1000X. The actual common successor equals

    M = 10^12 X^8−1 ± (1000X/9)(10X^2−1)(100X^2−1)(1000X^2−1).

The exact coefficient replay in the packet uses ordinary decimal reversal of repdigit blocks plus signed finite offsets. It stops at the first loss of factor 1000X^2−1. Negative sign retains that factor at rows 0,1,2,3 and loses it at row 4; positive sign loses it at row 1. Every recorded row is nonpalindromic.

The block cap is at most 12 digits, so the exact symbolic block formulas apply for X=10^k, k≥12. In retained rows, division of the numerator polynomial by 1000X^2−1 has integer coefficients whose sum is divisible by 9. Because X=1 modulo 9, this is actual divisibility of M_t by S−1, rather than just a formal factor. At loss, the numerator scaled by 1000^4 has exact remainders modulo S−1:

    989010000000000000 X       (negative sign)
    99000000000000 (1−X)        (positive sign).

The multiplier 1000^4 is invertible modulo S−1. For X≥10^12 the first residue cannot vanish (X is invertible and its coefficient is smaller than S−1); the second is nonzero with absolute value smaller than S−1. In each symbolic row, the nonzero polynomial of actual reversal minus the numeral has leading coefficient larger in magnitude than every lower coefficient, so cannot vanish at X≥10^12. These comparisons appear in the verifier. The remaining finite range m=5,7,...,23 has been exhaustively checked with exact literal arithmetic (70 continued rows).

At each lost-factor symbolic row, the packet's exact reduced-group rational-root test excludes any factor 10^c X^h−1, for integer c and positive h, **as a rational-polynomial identity**. This does not exclude an accidental numerical divisor for a particular m or a same-next alias to another factor representation.

Independent root replay included 24 source/alias cases at m=5,7,9,11,13,15,19,21,41,81,101,201, both signs, and 84 continued safe rows: literal identities, widths, and stated factor persistence/loss all passed. The formulas above explain the all-parameter alias and reembedding; the finite checks supplement rather than replace them.

## Reproduction

The local packet.json contains the generator, literal cases, exact coefficient replay and receipts, and rational-root selector. Run node verify.mjs in this checkpoint directory. It uses exact BigInt arithmetic and reads only the local packet; it does not invoke a proof assistant or modify the repository.
