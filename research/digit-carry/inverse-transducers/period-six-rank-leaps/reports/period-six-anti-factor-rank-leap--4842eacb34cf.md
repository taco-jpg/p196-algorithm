# Period-six anti-factor rank leap

**Scope:** one actual, all-parameter rank increase and a subsequent exact symbolic finite safe segment. There is no regenerative return here and no Lychrel-existence conclusion.

This uses the alternating-borrow anti-factor identity in `../anti-factor-borrow-tape/`.

Let s=6n+1, n>=0, m=2s, Q=10^m, M=999999. Let K,V be the first m decimal digits of periodic 120102 and 201021 respectively. Since Q is 100 modulo M,

    K=(120102 Q-10212)/M,
    V=(201021 Q-102120)/M.

Every pair of decimal positions in V-K starts a borrow at the units and stops it at the tens (pairs 12/20, 01/10, 02/21; the final truncated pair is 12/20). Thus the borrow tape is exactly (Q-1)/99. K has m digits. Let H=KQ+V and N=(Q-1)(H+1). The exact anti-factor borrow identity gives

    N+rev(N)=(Q-1)(T(H)+Q+1),
    T(H)=Q^2+H-rev(H).

The reversed prefixes, using the actual truncation phase, are

    rev_m(K)=(212010 Q-201021)/M,
    rev_m(V)=(021201 Q-120102)/M.

Because H consists of the full m-digit K and V, substitute these into T(H)+Q+1. All three coefficients in its quadratic in Q equal 100/91:

    T(H)+Q+1 = (100/91)(Q^2+Q+1),
    N+rev(N) = (100/91)(Q^3-1).

Set X=10^s and Qnew=X^3. Then (Qnew+1)/91 is integral, and the exact new anti-factor representation is

    N' = (Qnew-1)(Hnew+1),
    Hnew+1 = 100(Qnew+1)/91.

This is an actual rank increase from exponent 2s to 3s; actual digit width increases by one, not by s. For Q>=100, the source N is below 0.13 Q^3 whereas N' is above Q^3, so it is not a palindrome. The output decimal word is 1 followed by 098901 repeated (s-1) times, then 098900; it has leading 1 and trailing 0, hence is not a palindrome.

Example s=1: K=12, V=20, N=120879 -> 1098900. The next denominator-91 coefficients are 100 -> 109 -> 208 -> 406 -> 802. Their actual values are a(Qnew^2-1)/91; each consecutive coefficient differs from twice its predecessor, so every corresponding source is nonpalindromic. The next borrow breaks this specific factor representation.

## Exact continuation, not recurrence

The packet follows this same actual source after the rank leap for 100 ordinary reverse-add clocks. It uses exact periodic decimal segments with affine repeat lengths in n, reverses their order/digits, aligns segment boundaries by affine length comparisons, and resolves binary decimal carries through each common periodic block. Each comparison/stabilization holds throughout its recorded n-domain; the final threshold is n>=9. There is no palindrome in those symbolic rows. The extra independent integer audit evaluates three large valid n values per transition (300 checks).

After the first borrow in the denominator-91 representation, the symbolic number becomes a two-term rational polynomial in X^6. No larger symbolic anti-factor or repeated segment skeleton was found through the recorded 100 clocks. A finite selector on the existing rows at their individual minimal valid n values checked 14,714 larger anti-factor exponents and found no recovery. This is not a proof of absence beyond the recorded trajectory or at arbitrary parameter specializations.

The coefficient-search source identifies the above period-six leap and also records its broader finite candidate set. The checker reproduces the specific rank leap at s=1,7,13,19 and the next four factor phases, the coefficient search, the denominator-91 finite gate, and symbolic continuation. The root independently replayed literal rank jumps also at s=25,31, all exact.

## Reproduce

`node verify.mjs` (BigInt arithmetic only). Exact original packet SHA: 9ab3db0cab084db42e6f989ddc8957ed66c0b2b3. No Lean or infinite certificate is claimed by this checkpoint.
