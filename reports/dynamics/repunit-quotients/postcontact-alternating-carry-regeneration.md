# Postcontact alternating-carry repunit regeneration

Status: mathematical paper proof with independent deterministic integer regression tests, NOT Lean-kernel-checked and NOT a decimal Lychrel existence proof. All clocks below use the original ordinary decimal reversal (leading zeroes discarded), F(n)=n+reverse10(n). No abstract splice or timer is treated as an orbit certificate.

## 1. A genuine two-clock regeneration family

Let m>d>=2 with d even, B=10^m, D=10^d. Write R_j for reversal of exactly j padded digits, with digit index 0 at the units. Choose z in [0,D) such that z_i is in {6,7,8,9} for even i, and z_i+z_(d-1-i)=9 everywhere. Choose q digitwise palindromic with 10-z_i<=q_i<=z_i-1 at even i. These intervals are nonempty and q has actual width d. Set h=z+1 and Q=D+11z+10.

Then
    n0=(qB+q+h)(B-1)=qB^2+hB-q-h,
    n1=(D+z)B^2-z-1,
    n2=Q(B^2-1)
satisfy F(n0)=n1, F(n1)=n2. All three are nonpalindromic. B-1 divides n0, does not divide n1, and B^2-1 divides n2. Both d and m can grow; choices of individual mirrored pairs need not be stationary.

Proof. In the actual addition q+z each even column receives 0 and emits 1, while its odd mirror receives 1 and emits 0. The inequalities on q imply both assertions and no final overflow. The reversed internal carry word C equals (D-1)/99. Summing the true digit equation with reversed positional weights gives R_d(q+z)=R_d(q)+R_d(z)-99C=q-z, using R_d(z)=D-1-z. The real decimal blocks of n0 are q | z | B-1-(q+z), with the latter two blocks padded to m. Consequently
    R(n0)=(D-R_d(q+z))B^2+(R_d(z)-D)B+q,
which gives n1 exactly. Its blocks are D+z-1 | B^2-1-z, with true head width d+1 and low width 2m. As z_0>=6, subtraction of one from z does not borrow. Thus R_d(z-1)=R_d(z)-D/10, R_(d+1)(z)=10R_d(z), and R_(d+1)(D+z-1)=10R_d(z)-D+1. These yield
    R(n1)=10(z+1)B^2-D-10z-9,
and hence n2.

If n0 were palindromic, (D+z-2q)B^2=2hB-2q-h. The right side lies strictly between 0 and B^2 since B>=10D. If n1 were palindromic, (9z+10-D)B^2=D+9z+8, likewise impossible. The bound z<=4(D-1)/11 gives Q<=5D+6<B. Q-1 has odd width d+1 and is 1 modulo 9; the precontact criterion in section 3 excludes a palindrome at n2. Finally n1≡D-1 (mod B-1), with 0<D-1<B-1. This verifies exact physical normalization and every clock. □

Example d=2,q=11,z=09:
    (11B+21)(B-1) -> 109B^2-10 -> 209(B^2-1)
for every m>=3. For z=(09)^(d/2), Q=2D+9.

## 2. One-clock factor-retaining doubling obstruction

Let B=10^m, m>=3, n=(qB+r)(B-1), 1<=q<10^(m-2), 0<=r<B. If B-1 divides F(n), and B^2-1 divides F(n) but not n, then F(n) is a palindrome. This is valid at arbitrary short-head postcontact clocks.

Carry necessity. For r>q set v=r-1,u=v-q,d=digits(q),E=10^d. The exact blocks are q,u,B-1-v. If C is the reversed internal carry word for u+q=v in m padded columns, summing the digit equation gives R_m(v)-R_m(u)=R_m(q)-99C and R(n)≡99EC modulo B-1. For 0<r<=q, q>=2, set t=q-1,a=r-1,b=q-r,d=digits(t),E=10^d. The blocks are t,B-1-b,B-1-a; the carry word C of a+b=t gives R(n)≡-99EC modulo B-1. For r=0 reversal retains the factor directly.

Factor retention forces (B-1)|99C. If m is odd, gcd(99,B-1)=9 and C< (B-1)/9. If m is even, C<2(B-1)/99; the sole possible nonzero value (B-1)/99 would force c_(m-2)=0,c_(m-1)=1. The short head has zero digit at position m-2, so a new carry there is impossible in u+q, or in a+b. Thus C=0.

For r>q, write v=EH+L, K=L-q. Carry freedom makes q+K=L digitwise. Exact reversal gives the next quotient A'=F(n)/(B-1):
    A'=(q+E-R_d(L))B+E(H-R_(m-d)(H))+L+1-R_d(q).
Modulo B+1 it equals
    E(H-R_(m-d)(H)-1)+K+1+R_d(K).
This integer is strictly between -B and B, hence must vanish if B+1 divides A'. Reducing modulo E gives K+R_d(K)=E-1, then H=R_(m-d)(H). The digit sums of K with its reversal are 9 without carries. Since q+K is carry-free, q_mirror<=K_i; hence q+K-R_d(q) has no borrows, true width d, and complementary mirrored digits. The exact quotient is A'=Q(B+1), Q=q+K+1-R_d(q), and Q(B^2-1) is palindromic by section 3.

For 0<r<=q, q>=2, the exact carry-free quotient is
    A'=(q+E-R_d(a))B+r+E-R_d(t).
Modulo B+1 this equals -b-R_d(b), whose magnitude is <B+1. Thus B+1 divides A' only if b=0, so r=q and the larger factor already divided n. The case q=r=1 already has that factor. For r=0,q>=2, A'=qB+E-R_d(t); B+1 dividing A' forces t+R_d(t)=E-1 and yields q(B^2-1), a palindrome. For q=1,r=0, F(n)=B^2-1. □

The same formulas yield A'≡2 modulo 9 for r>q or r=0, and A'≡4 modulo 9 for 0<r<=q. In particular a short-head factor-preserving source with r>q and A=qB+r≡2 modulo 9 cannot itself be palindromic. The positive two-clock gate escapes the obstruction through first-clock loss.

## 3. Safety through the entire next precontact interval

For n=A(T-1), T=10^p, 1<A<=T, x=A-1, e=digits(x), the actual blocks x | T-1-x give
    R(n)=(10^e-R_e(x))(T-1),
    x_next=x+10^e-R_e(x).
The palindrome criterion is x+R_e(x)=10^e-1, implying x≡0 modulo 9. The next x always equals 1 modulo 9, grows by at least 1, and increases its width by at most 1. Thus a regenerated Q-1, which is already 1 modulo 9, is safe throughout precontact and eventually crosses the base.

For section 1 take T=B^2, p=2m, x=Q-1 initially of odd width d+1<p. At odd width e, R_e(x)≡x modulo 11 and x_next≡-1. At even width, x_next≡2x+1 modulo 11, preserving -1. No widths are skipped. Thus at the final even-width precontact clock x≡-1 modulo 11, so x is not an ordinary palindrome. The first crossing is x_next=T+Delta with Delta=x-R_p(x)>0 and Delta≡9 modulo 99 (modulo 9 it is zero and modulo 11 it is -2).

The actual contact integer is
    n_contact=(T+Delta+1)(T-1)=T^2+Delta*T-Delta-1.
It cannot be palindromic: matching its leading 1 would require Delta≡8 modulo 10, so subtraction of 1 from Delta is borrow-free. Exact reversal of the blocks 1 | Delta-1 | T-1-Delta would then be (10(T-R_p(Delta))-1)(T-1). Equality with n_contact forces Delta+10R_p(Delta)=9T-2, impossible modulo 9.

Thus every clock from n2 through first contact is safe, including the real crossing. The missing deterministic bridge starts at q=1,r=Delta+1,Delta≡9 modulo 99. No proof yet connects this contact to another section-1 gate.

## 4. Early alternate-period switching obstruction for this family

For n=A(B^2-1), 1<=A<=B^2/1000, no section-1 gate at period m'>m is possible. If C=10^m'>=B^2 then n<C^2. Otherwise let g=gcd(2m,m'), U=10^g, beta=U-1, J=(C-1)/beta, K=C^2/B^2, P=B^2/C=C/K. Divisibility by C-1 requires A=jJ by the repunit gcd identity. Since J>=C/U, j/beta<=P/900. For P=10, n<C^2; otherwise P>=100.

Write A_C=j(C^2/K-1)/beta=qC+r. Set L=jC-K beta q, v=(L-j)/beta, an integer. The floor defining q implies L<K beta+jK/C, hence v<K. Substitution gives h=r-q=vP-w with w=j(K-1)/(K beta)-v/K. If h>0 then v>=1. Since w=vP-h is integral and w>-1, 0<=w<j/beta<=P/900<P/100. Thus z=h-1=(v-1)P+(P-1-w) has two adjacent 9s in its low P-block. This contradicts the required alternating gate. □

All section-1 outputs have Q<B<=B^2/1000 (B>=1000). They cannot immediately serve as a new gate at a higher period; nor can their early precontact iterates while the coefficient remains below that bound. This is scoped to the alternating gate, not all repunit families.

## 5. Exact loss/recovery ledger for continuing the postcontact bridge

For arbitrary n of true width L, let y=F(n), c_i the actual ordinary addition carries, c_0=0,c_L=e, and W=sum_(i=1)^(L-1)c_i*10^(L-1-i). Symmetry of raw pair sums gives
    R_L(y-e*10^L)=y-99W-10e.
Consequently F(y)=2y-99W if e=0, and F(y)=11y-99(10W+1) if e=1.

For a section-2 source, let C0 be its block-addition carry word, sigma=+1 for r>q or -1 for 0<r<=q, E=10^(actual head width), J0=(B-1)/gcd(B-1,99). Exact old-factor recovery at the second clock is equivalent to
    W≡sigma*2E*C0 (mod J0)             (flat first clock)
    10W+1≡sigma*11E*C0 (mod J0)        (growth first clock).
These are exact necessary and sufficient residue conditions, with all true physical carries and center in W. Period doubling further requires B+1 dividing the recovered quotient and every intermediate actual state nonpalindromic.

## Verification and open obligation

Independent local Python checks: 380 gate instances (including varying arbitrary mirrored pairs), 165 deliberately extra-factor early-switch cases, 299970 exhaustive small short-head factor-preserving cases, 1000 random exact physical carry identities plus gate checks. All passed. The longest sampled precontact interval was 246 clocks; that number is not a survival or existence certificate. The universal claims above use the symbolic arguments, not the sample counts. The accompanying regression script is separate from the proof.

Lean 4.19.0 was unavailable locally; no Lean theorem, kernel certificate, custom axiom, sorry, admit or native_decide is asserted. Repository definitions unchanged. The supplied packet identifier d5d5e5d0ce7e19c10d6044c74ce1a2b80769dafa did not resolve as a GitHub commit, so this derivation is independent of its private contents. Serotine registration returned AGENT_LIMIT. No workspace message was sent.

OPEN: construct a forward-closed sequence of postcontact bridges. The family proves availability of gates at unbounded widths, not successive regeneration from one finite seed. The all-time existence goal remains unproved.
