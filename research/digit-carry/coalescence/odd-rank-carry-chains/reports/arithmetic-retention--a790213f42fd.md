# Arithmetic-only rank retention forces balance through eleven blocks

Paper proof, complementing README.md and HIGHER_MASS.md. No existence result or Lean acceptance. This concerns actual rank divisibility, not assumed balanced multidigit blocks.

Let n have actual width L and p be odd. Let k=ceil(L/p)<=11. Let X_i be sums of ordinary decimal digits in residue class i mod p, so 0<=X_i<=9k. Assume both n and its original decimal reversal are divisible by M=10^p-1.

Numerically S=sum_{i=0}^{p-1} X_i 10^i is a positive multiple ell*M: modular reduction of n gives divisibility, and n>0 gives S>0. Normalize the p coefficients with initial carry a_0=ell-1, since S+ell-1=ell*10^p-1. The p resulting low digits are all 9 and terminal carry a_p=ell-1. Thus there is a nonnegative cyclic carry profile a_i with

    X_i+a_i=9+10a_(i+1).

This uses genuine finite ordinary base-ten normalization of the aggregate, not a guessed cyclic carry tape. At a maximal a_(i+1), the relation gives 10A<=9k+A-9, hence A<=k-1<=10. The same construction for the actual reversed number (allowing its leading zeros in width L) gives cyclic profile v_i with the same bound. Its aggregate coefficients are X_(R-i), where R=L-1 mod p. Therefore

    X_i = 9+10a_(i+1)-a_i
        = 9+10v_(R-i+1)-v_(R-i).

Set b_i=v_(R-i+1). Then for every cyclic i,

    a_i+10b_i=10a_(i+1)+b_(i+1).

Modulo 11, the weighted value w_i=a_i+10b_i alternates sign between successive i. Its period p is odd, so w_i=-w_i mod 11, hence w_i=0 mod 11. Thus a_i=b_i mod 11. Since both lie in [0,10], they are exactly equal; the recurrence gives a_i=a_(i+1). All profiles constant, and every X_i equals 9ell.

Consequently **simultaneous arithmetic divisibility of n and reverse(n) at an odd rank, with at most eleven padded blocks, automatically gives the full balanced digit-column mass**. No assumption of palindrome, one-hot encoding, fixed width, or equal blocks is needed. The arbitrary actual reversal offset R is included.

Corollary: if an all-time corridor assigns each actual state n_t an odd rank p_t, width<=9p_t, odd arithmetic block mass ell_t, and BOTH n_t and its next ordinary reverse-add value divisible by 10^p_t-1 (old-rank retention at that clock), then each state is balanced at its own assigned rank. Therefore the nine-block global obstruction of HIGHER_MASS.md applies: a palindrome-free such infinite corridor is impossible. This rules out the arithmetic-only retained-rank loophole, but not rank changes without old-divisor retention, folded-only gauges, wider block counts, or intermittent unbalanced clocks.

Formal draft ArithmeticRetention.lean.txt supplies the abstract weighted cyclic congruence/constant-profile lemma. The decimal normalization and modulus adapters remain to be checked in Lean 4.19.
