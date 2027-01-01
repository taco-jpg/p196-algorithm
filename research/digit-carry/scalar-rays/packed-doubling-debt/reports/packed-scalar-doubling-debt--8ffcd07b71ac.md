# Full packed scalar: exact doubling forces a palindrome in at most three clocks

Date: 2027-01-01. Scope: original decimal reverse-and-add, all finite positive integers, actual width, actual carries, actual odd center. **Paper derivation, not a kernel-checked theorem or Lychrel existence proof.** No accepted all-time safe finite root is supplied. The three supplied source references (ClosedScalarArithmetic 31d395…, PackedScalarStep 0e4f9b…, ScalarBadArithmetic 5a807a53fee44c2d2c1cf93559a83833f518ed8f) did not resolve through the GitHub commit endpoint; default main was readable. The convention below was independently reconstructed and matches the supplied seed (3,97,10) and Bad formula. Novelty relative to unavailable sources is unverified.

## Exact coordinates and four arithmetic transitions

Use LSD-first input digits d_i (0 <= i < L), q_i = d_i+d_(L-1-i), m=floor(L/2), e=L mod 2, Q=10^m. Put r_-1=0, r_i=floor((q_i+r_(i-1))/10), output digits s_i=q_i+r_(i-1)-10 r_i and growth g=r_(L-1). All r_i are bits. There is an additional leading digit 1 exactly if g=1. Define B=sum_(i<m) q_i 10^i+e*c Q, where c=d_m for odd L and zero otherwise; R=sum_(i<L) r_i 10^i. A=R mod Q, H=sum_(i<m) r_(L-1-i) 10^i, a=r_(m-1), and z=r_m in odd width (0 in even width). The rightmost/low digit of H is g. No free carry is supplied.

Let U=sum_(i<m)s_i10^i and V=sum_(i<m)s_(L-1-i)10^i, both measured using the input width. With T=sum_(i<m)q_i10^i,
    U=T-a Q,
    V=T+floor(H/10)+w Q/10-10H,
where w=a for even L and w=z for odd L. The identities follow by shifting the incoming/outgoing carry sums; U's low half telescopes. For g=0, B'=U+V+e*s_m Q, where s_m=2c+a-10z in odd width. For g=1, the new leading 1 shifts the high folded half by one place: B'=U+10V+1+e*s_m Q. In the even-growth case, the displaced high-half top digit is precisely the new odd center; in the odd-growth case the old center is the last low-half digit. Substitution, using 10 floor(H/10)=H-g, gives the four identities, valid for m>=1:
    even F: B'=2B-99 floor(H/10)-9 a Q/10
    odd  F: B'=2B-99 floor(H/10)-99 z Q/10
    even G: B'=11B-99 H
    odd  G: B'=11B-99 H-9(c+z) Q.
For L=1 the separate direct formula is B'=2B-9g. This agrees with actual integer reversal, including trailing zeros and canonical width.

## Scalar doubling theorem (paper proof)

Write Delta=B'-2B. A palindrome at the next step occurs precisely for R=0 or B=11A (the supplied Bad criterion). The following stronger delayed statement is exact:
    next palindrome => Delta=0
    Delta=0 => a palindrome within 1, 2, or 3 ordinary additions.
Thus existence of a finite positive seed with finitely many palindromic visits is equivalent to existence of one with finitely many scalar doubling events; by taking its eventual tail this is equivalent to decimal Lychrel existence.

For F, the displayed nonnegative carry debts vanish exactly when R=0: a carry requires some raw q_i>=10, and symmetry places such a q in the high half or at the odd center. Thus no high or center carry implies no low carry either. The one-digit case is direct.

For G, write h_i=r_(L-1-i) and D=sum_(i<m)(q_i-11 h_i)10^i. Actual high-side normalization gives -2<=q_i-11h_i<=9: h_i=0 forces q_i<=9, while h_i=1 forces q_i>=9 and q_i<=18. Therefore D<=Q-1. D=0 iff every signed digit is zero: reduce modulo 10 to make the first signed digit zero, divide by 10 and induct. The full scalar identity is
    Delta=9(D-e z Q).
If Delta=0, then z=0 (when odd) and D=0, since D<Q. Hence every paired q_i is 0 or 11 and its corresponding high carry is q_i/11. All low carries are the same bits, by actual normalization; no neutral 9 is involved. The outer q_0=11 since g=1. Even G therefore gives B=11A and a palindrome immediately. Odd G gives the same iff c=0; otherwise z=0 means 1<=c<=4, and these scalar doubling aliases must be treated by a delay.

### Exact delay at the true odd center

Let b_i=q_i/11 for 0<=i<m, b_-1=0, b_m=0; b_0=1. The low digits of the output are b_i+b_(i-1), high digits are b_i+b_(i+1), the new leading digit is 1, and the old center digit is 2c+b_(m-1). In the new even width 2m+2, every mirrored pair outside the middle has sum at most 4 (the outer pair is 2). The unique middle pair has sum 2(c+b_(m-1)).

If c=0 the output is already a palindrome. If 1<=c<=4 and c+b_(m-1)<=4, all new q are <=8, so R'=0 and the second addition is a palindrome; the first output was not.

The remaining case is c=4, b_(m-1)=1. The unique middle pair sum is 10 and all others <=4. The next operation has no growth, with exactly the two central outgoing carries equal to 1. The resulting middle pair sum is 1, its adjacent folded pair has sum <=9 (2q+1), and all other pairs are <=8. Thus R''=0 and the third addition is a palindrome. Neither of the first two outputs is a palindrome (first has unequal middle digits; second is a no-growth addition with nonzero carries). This argument covers m=1, where the adjacent pair is the outer pair.

Sharp actual examples:
- 605 -> 1111.
- 219 -> 1131 -> 2442.
- 249 -> 1191 -> 3102 -> 5115.
The forward implication (palindrome => doubling) follows directly from R=0 or q_i=11h_i with zero odd center. For eventual avoidance the shift in time is at most three, so finitely many doubling events iff finitely many palindrome hits. Taking a tail after the last hit yields a positive Lychrel seed, if one exists.

## Nonstationary arithmetic resource, and its precise limitation

The four identities have the form B_(t+1)=lambda_t B_t-9 E_t, where lambda_t=2 on F and 11 on G and E_t is nonnegative. Specifically E=11 floor(H/10)+a Q/10 (even F), 11 floor(H/10)+11z Q/10 (odd F), 11H (even G), 11H+(c+z)Q (odd G). For L=1 use E=0 on F and choose the direct separate formula on G (E=c+1 because 11c-9(c+1)=2c-9). With P_0=1 and P_(t+1)=lambda_t P_t,
    B_t/P_t = B_0 - 9 sum_(j<t) E_j/P_(j+1).
This is an actual global monotone scalar resource for arbitrary physical width calendars, not a stationary projection. It does not exclude doubling: it is unchanged at F-doubling events, and a G-doubling multiplies it by 2/11. The denominators grow without bound. Indeed B_t <= 11*10^floor(L_t/2), L_t=L_0+G_t, P_t=2^F_t 11^G_t, so B_t/P_t tends to zero for every infinite orbit. There is no uniform positive remaining resource or positive toll for a Bad event. The weighted total is exactly B_0/9 in the limit; this is not a finiteness argument.

A second useful exact debt tracks alternating width. At an odd-to-even growth with previous odd center c, outgoing center bit z, new half-width m and T=(-1)^m B mod 11, T=-2(c+z) mod 11. During each subsequent even-width F, T'=2T-2a mod 11. After k such F steps,
    T = -2 [2^k(c+z) + sum_(j<k) 2^(k-1-j) a_j] mod 11.
Even-width G-doubling requires this bracket divisible by 11. Since c+z is in {0,1,2,3,4,6,7,8,9,10}, one F after even-width entry can lead to G-doubling only if c=z=a_0=0. This is a necessary obstruction at an actual width transition, not a global closure argument. At most four successive F clocks can occur (the positive outer q doubles at least until it exceeds 9), and four cannot precede a G-doubling (which requires outer q=11). For two F clocks the possible (c+z,a_0 a_1) are (0,00),(2,11),(8,01). For three: (0,000),(1,011),(2,110),(4,001),(6,111),(8,010),(9,101). These are exact modular restrictions only; do not assert physical realizability.

## What remains

An actual seed and a nonempty forward-closed full-state set avoiding Delta=0 (or a well-founded bound on its occurrences) remain absent. A fixed positive B-11A cone already fails on 196 at clock 9, where (L,B,R)=(8,11171,111100), A=1100, and B-11A=-929. No finite test or sign change is used to infer all-time avoidance. A more general sign cone with width-changing debt remains open.

A separate Std-only Lean draft formalizes the bounded signed-digit arithmetic, the exact growth-doubling debt equivalence under its stated scalar transition, and the eventual-avoidance transfer under the two temporal implications. The actual digit-to-scalar bridge and three-clock delay above are paper proofs, not Lean declarations. Lean 4.19 was not installed in the available local runtime; network access could not retrieve it. Do not report a kernel check, axiom audit, or completion of existence. A direct regression over integers 1..100000 matched the four formulas, original Bad test, and the claimed delays (15,285 immediate, 248 delay two, 72 delay three, 84,395 nondoubling); this is diagnostic only.
