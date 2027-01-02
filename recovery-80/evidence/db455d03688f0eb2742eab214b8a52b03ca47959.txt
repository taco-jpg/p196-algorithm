# Strict pal-trailing-zero CA local adapter and capped exact preimage closure

Source evidence for the pal quotient strict subset, not a no-go theorem or an all-time proof. Parent/resource cap: 30000 reachable raw product states per preimage, 24 iterations, no enlargement.

Let P be a positive palindrome of true width d, leading8, and put M=10P. Index digits p_i high-first, zero outside the finite interval. For every adjacent sum s_i=p_(i-1)+p_i require s_i!=9 and set k_i=[s_i>=10]. Product11 has actual carry bits k_i, so they are palindromic on the d+1 columns. Its digit-sum raw word in the next reverse-add is exactly
\[
U_i=2(s_i-10k_i)+k_(i-1)+k_(i+1)
\]
by reflected carry symmetry. Require also U_i!=9 and define D_i=[U_i>=10], Q_i=U_i-9D_i. Then D is palindromic, Q digits lie in0..9 and form a palindrome of length d+1 with leading8 provided p1>=2 (the boundary s0=8,k0=0,k1=1 gives U0=17,D0=1,Q0=8). Outer zeros remain zero: the adjacent external sums are0 and the boundary k0=0 (likewise the far-right reflected end). The actual first step M→11P is F (11P<10^(d+1)); since leading8 and p1>=2 with strict s1>=10, 11P has leading9 and units8, so its next reverse-add is actual G and width increases. The resulting n2 has the same raw folded sums as 10Q: if S is its digit polynomial then S+rev(S)=(1+x)U+(x-10)D+(1-10x)D=(1+x)(U-9D) as formal polynomials. Hence their literal next integers equal11Q. M,11P,n2 are all nonpalindromic (endpoints8/0,9/8,1/7 respectively). An invariant containing a finite actual pal P would thus give an all-time safe original orbit, despite intermediate virtual same-folded replacement.

The exact local CA is extended purely syntactically to nonpal finite words to define a regular language. Its streaming evaluator remembers last3 digits, reads the fourth, and emits Q; it validates all adjacent sums and U at every window. It requires input first/last8, starts with zero padding, withholds output on reading the first digit, and appends two zeros at the true end to emit the last two output digits. The target initially accepts exactly words of length>=2 whose first/last digit is8. Its preimage under this evaluator is the base strict admissible language, including the boundary p1>=2 via the leading Q0 check. Subsequent iterations take exact deterministic preimages, discard unreachable states, and minimize by full-signature partition refinement. As preimages include strict admissibility, the sequence is descending. Stable nonempty language would still need an accepted finite palindrome; the checker includes exact paired-state palindrome extraction but never reaches a stable language.

Result:
- first preimage 1725 raw reachable states, 35 minimized, 2 accepting;
- second preimage 4367 raw reachable states, 459 minimized, 14 accepting;
- third preimage reaches fixed raw cap30000 before completion.

**UNKNOWN**, not empty and not a finite-seed obstruction. No further cap or language expansion. Separate literal big-integer sanity uses 5000 deterministic pal P, of which1859 satisfy the local strict gate; all 1859 pass exact actual FG, true widths, samefold10Q, and original nonpal checks on all three rows. This validates the local adapter, not all-time closure.

Immutable checker: 774a4b4d2c725bcd015ae91622496a22cdd091c0.
