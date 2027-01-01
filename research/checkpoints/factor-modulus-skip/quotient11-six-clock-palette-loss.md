# Quotient11 six-clock palette return loses four stock cells

**Scope:** Exact original decimal arithmetic for arbitrary independent a,b>=4, positive finite n0=11K0 with K0=2^a 6^b 2^a (digit words). Six true reverse-add clocks and all seven nonpalindromic rows. Palette restores after true width+2, but all three runs lose four stock digits each and nontrivial caps are born. No recurrence or Lychrel proof, no Lean claim. No trajectory beyond this six-clock macro was considered.

## Faithful quotient

If n=11K, reverse(n) is divisible11 whenever n is (reverse preserves divisibility11 at any actual width), hence the quotient evolves exactly. Write K low-to-high digits d_i, i=0..L-1, and multiplication-by11 carries c_0=0, c_(i+1)=[d_i+d_(i-1)+c_i>=10], d_(-1)=0. Suppose 11K has exactly L+1 digits (this must be checked; in general L+2 is possible). The final product digit is d_(L-1)+c_L in 1..9, so no extra carry beyond it. Reverse the full base10 multiplication digit equation to get

    rev(11K) = 11 rev(K) - 99 C,
    C = sum_{j=1}^L c_j 10^(L-j).

Here rev is actual integer reversal, and any leading zero digits in a padded reversal do not affect its value. Thus the true next quotient and exact palindrome test are

    K' = K + rev(K) - 9 C,
    11K is a palindrome iff rev(K)-K = 9 C.

The formula follows directly by reversing the digit identity n_i=d_i+d_(i-1)+c_i-10c_(i+1). It is not a modified reversal operation.

## All-parameter true macro

Juxtaposition means digit concatenation, and exponent means repeated digit. The exact quotients from t0 through t6 are

    K0 = 2^a 6^b 2^a
    K1 = 4^(a-1) 52 3^(b-1) 4^a
    K2 = 8^(a-1) 95 6^(b-2) 59 8^(a-1)
    K3 = 16 7^(a-2) 91 3^(b-2) 19 7^(a-1)
    K4 = 84 5^(a-3) 714 6^(b-3) 417 5^(a-3) 48
    K5 = 159 1^(a-3) 528 3^(b-4) 2934 1^(a-4) 097
    K6 = 850 2^(a-4) 5821 6^(b-4) 1285 2^(a-4) 058.

All exponent-zero runs are omitted. Actual n_t=11K_t have one more digit than their respective K_t, actual calendar F,F,G,F,G,F and width+2. This handles the real reflection-axis shift: K3 and K5 grow by one digit each, rather than imposing fixed-width bulk pairing.

Safety: K0,K2,K4,K6 are palindromes with nonzero multiplication carry (e.g. central 6+6, or outer 8+5 etc), so 11K_t cannot be palindrome by the exact formula. At K1 all multiplier carries are0; the first differing digit between K1 and its reverse is the first 5 after 4^(a-1), where the reverse still has4, so n1 is not palindrome. At K3 and K5 the actual 11K_t has leading1 and unit7. Thus every real row is safe, including the full true center, regardless of parity of b.

## Exact symbolic verification

Companion [quotient11-six-clock-palette-loss.js](quotient11-six-clock-palette-loss.js), blob `c3b4fb27fb1cf433365b05d57be19f171d1dfc51`, verifies all six identities as symbolic integer polynomials, with no parametric horizon or sampling argument. Partition the parameter domain into a=4,a=5,a>=6 and likewise b. This handles the exact zero/one-length run edge cases; in the variable region all required nonempty runs have length at least two.

For each of the nine logical domains and each word, the multiplier carry is computed once at the first digit of each run, then on all remaining digits by its constant transition (2d is even, so a repeated digit settles the carry immediately). The true extra leading digit is checked in 1..9, establishing the exact quotient formula everywhere. The reversed carry tape C is itself represented as a symbolic word. Any repeated digit d of length ell, sitting at decimal offset k, contributes d(10^ell-1)10^k/9; all ell,k are affine in a,b. Thus 9 times any word is a finite exact Laurent polynomial in X=10^a,Y=10^b with integer powers of ten coefficients. The script combines like monomials after a common power-of-ten scaling, and checks that every coefficient of K_t+rev(K_t)-9 C_t-K_(t+1) is zero. This is an identity for all parameters in the domain, not agreement at sample lengths. It also checks the width differences and palindrome safety conditions above. All 54 symbolic identities passed; two direct literal traces supplement the algebra.

The return palette 2/6 at t6 is real but **depleting**: both a and b decrease by four and the outer/interior guard words 850 and 5821 are not those of the start. Even for a,b arbitrarily large this is only finite safe transfer. Nothing here implies a repeat of the six-clock word, terminal regeneration, or an infinite orbit.
