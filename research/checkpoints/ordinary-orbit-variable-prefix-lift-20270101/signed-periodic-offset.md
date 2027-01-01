# Signed borrow continuation: exact periodic-affine family

Status: exact paper reduction for a sufficient signed family, not a completeness claim for general signed lifts. No witness found. Original decimal reversal and actual integer steps only.

Let k>=1, P=10^k, M=P-1, 1<=z<M, delta in {0,1}. Write signed c=z-delta M, b=z+delta (so c=b-delta P). For actual w sufficiently large (w>=4k+3 is a uniform convenient choice), put W=10^w, s=w mod k, r=R_k(z), and
  Z=floor(r W/M), rho=r W mod M, a=R_k(rho).
Choose eps in {-1,0,1,2}, A=R_w(Z+eps), Y=A+delta, N=P A+b. Require true widths w,w+k. This is an exact finite positive source, not an externally prescribed clock. As 1<=rho<M and Z has repeated r digits, bounded epsilon cannot change its first k digits for w>=4k+3. Thus A mod P=z; Y mod P=b. The exact low-digit borrow is
  h=(R_k(z)-R_k(z+delta))/P,
  R(Y)=R(A)-h W.
No arbitrary carry is used.

Set L=rho(P+1). The last 2k digits of Z are L; 0<L+eps<P^2, so the entire reversal correction is localized:
  eta=[R_(2k)(L+eps)-R_(2k)(L)]/P^2,
  alpha=a/M+eta,
  gamma=r/M-h,
  e=rho-eps M.
Then the exact whole-number identities are
  Y=alpha W-c/M,       R(Y)=gamma W-e/M,
  N=P alpha W-c/M,     R(N)=P gamma W-e/M,
  S(N)=P S(Y)+c+e.
The formula for N follows from N=P Y+c. For R(N), use R(N)=R_k(b)W+R(A) and R_k(b)=r-P h. This proves the last equality without assuming alignment of an external symbolic word.

For a continuing same-gap edge define c'=c+e, beta=alpha+gamma, and let g be the actual width increment. For sufficiently large w, g=1 iff beta>1 or (beta=1 and c'<=0); otherwise g=0. The same bit applies to both whole integers because the two next values are beta W-c'/M and P beta W-c'/M. Width validity is checked at both states. Require -M<c'<M, c'!=0, set delta'=[c'<0], z'=c' mod M, s'=(s+g) mod k. Exact all-width closure reduces to
  alpha(z',delta',s',eps')=beta/10^g
for some eps' in {-1,0,1,2}. With the normalized head defect, this is
  10^g eta' = eta-h-j,  j=(10^g a'-a-r)/M in Z.
The integer congruence follows by rotating z and z': 10^w a==z, 10^w r==rho, z'==z+rho modulo M. The borrow h supplies precisely the head-scale term absent from the positive-suffix impossibility proof; it can in principle cancel a growing decimal denominator. No global cancellation cycle is established.

**Palindrome synchronization in this family.** The exact tests are
  (alpha-gamma) W=(c-e)/M for Y,
  (alpha-gamma) P W=(c-e)/M for N.
If alpha=gamma, either both are palindromes (c=e) or neither is. If alpha!=gamma, neither is a palindrome for sufficiently large w, since the parameters belong to a finite set at fixed k and |c-e| is bounded. Thus an all-time closed safe cycle here would already produce a Lychrel tail of Y itself; it cannot perpetually shadow an ordinary orbit having infinitely many palindromes while N avoids them.

The diagnostic graph uses exact integer common denominator M P^2, not floating point. Counts (k, valid source states, exact symbolic edges, directed cycles):
  1, 30, 7, 0
  2, 660, 162, 0
  3, 10608, 2405, 0
  4, 141504, 31826, 0
Every included source and edge was also replayed using ordinary whole-number decimal reversal at w>=4k+3 with the matching residue. This is only a scoped exclusion of these finite families, not a fixed-k completeness theorem for every signed remainder and not an unbounded-k impossibility. The excluded endpoint z=0, variable k, changing non-power-of-ten multipliers and non-prefix quotient relations remain open. No accepted Lean proof or decimal existence result. See signed-periodic-check.py.