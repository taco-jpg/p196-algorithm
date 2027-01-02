# All-rank quaternary obstruction (including rank 1)

This extends the analytic rank>=2 result in QUATERNARY.md to **arbitrary ranks m>=1**. It uses a finite endpoint descent certificate over 2,304 states, not a bounded search over actual numerals. The certificate is in verify_all_ranks.py. All original carry rules and actual width are accounted for. No decimal Lychrel existence result is asserted.

## Theorem

Let C4 be the set of positive integers n=(10^m-1)U with arbitrary m>=1 and ordinary quotient digits in {0,1,2,3}. No sequence of eleven consecutive original reverse-add transitions can have all twelve states in C4 and nonpalindromic. In particular, rank-1 bridges and alternating ternary/quaternary roles do not give an all-time safe grammar.

## 1. Carry equations

Use notation in README and QUATERNARY.md. All formulas for the reversed borrow tape and numerical identity are valid for rank 1 as well. Define
 C(x)=(x^m-1)(x^delta U-R)+(x^2-1)E-x^delta(x^r-1)V.
Then C(10)=0, |C_i|<=10, and integer carries z_(i+1)=(C_i+z_i)/10, z_0=0, satisfy |z_i|<=1. In particular a coefficient of magnitude <=8 resets the outgoing carry.

Let k,l be the ordinary source/target quotient lengths, L=k+m. Suppose k,l>=3. Let source head digits be h,p,c, source low digits t,q,s (units first), target head digits H,P,J and low digits T,Q. Borrow e_j as in README. Let b=e_(L-3), a2=e_(L-2), a1=e_(L-1). With brackets denoting indicators,
 e1=[t>0]
 e2=[ [m=1]*t-q-e1<0 ]
 e3=[ [m=1]*q+[m=2]*t-s-e2<0 ]
 a2=[ c-[m=1]*p-[m=2]*h-b<0 ]
 a1=[ p-[m=1]*h-a2<0 ].
These follow directly from the shift/subtract normalization. They are valid at k=3 even when head/low digits overlap; treating s and b as freely selectable is a sound overapproximation.

The target padded polynomial degree K equals L-1+epsilon+delta', with epsilon actual width growth and delta' target short-product correction. Growth means new actual leading digit 1, whereas any short product of rank>=1 has leading digit 9. Thus K in {L-1,L}.

The coefficient at 0 has magnitude <10, hence C_0=0 and z_1=0. In a full source, T=t-h+a1, so t=0 is impossible (T<=0 but actual H(n) then has nonzero units). In a short source, h=1, a1=1. At coefficient 1 in the short case the magnitude is at most 5, hence C_1=0 and z_2=0. This gives T=t-p+a2+[m=1]h.

At degree L-1, whether K=L-1 or L, the difference coefficient has magnitude <=7: source full high part h-t+e2 in [-2,3], short high part p-t+e2-[m=1]h in [-4,2], plus a negative target digit and (only if K=L and r=1) its leading digit. Thus z_L=0. The source coefficient at L is 1 in the full case and 1+e1 in the short case. Therefore K=L and H is that coefficient. This conclusion is independent of internal carries.

Writing eta=z_(L-1), theta=z_(L-2), the degree-(L-1) and degree-(L-2) equations give
 P=P0+eta, J=J0+theta-10*eta,
 eta,theta in {-1,0,1}.
The full-source formulas are:
 H=1,
 P0=h-t+e2+[r=1],
 T=t-h+a1,
 Q0=q-p+a2-[m=1]*(t-h)+[r=1]*T,
 J0=p-q+e3-1-[m=1]*(h-t)+[r=1]*P+[r=2].
At degree 1, C_1=Q-Q0, so Q congruent Q0 mod 10. In the short-source case:
 H=1+e1,
 P0=p-t+e2-[m=1]*h+[r=1]*H,
 T=t-p+a2+[m=1]*h,
 Q0=q-c-a1+b-[m=1]*(t-p)+[m=2]*h+[r=1]*T,
 J0=c-q+e3-e1+[m=1]*(t-p)-[m=2]*h+[r=1]*P+[r=2]*H.
At degree 2, C_2=Q-Q0 and incoming z_2=0, so Q congruent Q0 mod 10. These congruences allow all possible outgoing low carries.

**Crucial rank-1 self-step restriction:** when m=r=1 the numerical equation divides by 9 to yield
 10^delta V=10^delta U-R(10)+11E(10).
The polynomial difference x^delta U-R+(x+1)E-x^delta V has coefficients in [-6,5], hence evaluation at 10 forces it identically zero. Multiplying by x-1 implies C(x)=0 and eta=theta=0. The carry-aware graph must include this restriction; dropping it creates spurious cycles.

## 2. Finite all-width abstraction

A state (mcat,h,p,c,t,q) has mcat=min(m,3), where category 3 means all m>=3. The head h lies in {1,2,3}, the other four digits in {0,1,2,3}. Thus exactly 3*3*4^4=2304 states.

The short width threshold is U<10^(k-1)/(1-10^(-m)), whose normalized decimal expansion is 1.111... for m=1, 1.0101... for m=2, and 1 followed by m-1 zeros then 1 etc for m>=3. For m=1, the head h>1 forces full; h=1,p=0 forces short, p>1 forces full, p=1,c=0 forces short, c>1 forces full, p=c=1 permits either in the overapproximation. For m=2, h>1 or p>0 forces full; h=1,p=0,c=0 forces short, c>1 forces full, c=1 permits either. For m>=3, h>1 or p>0 or c>0 forces full; otherwise both are permitted.

For each state enumerate allowed delta, all s in 0..3, b in 0..1, target rank category r in 1..3, eta/theta in -1..1 subject to the self-step restriction, and Q in 0..3 satisfying its congruence. Retain all digit-valid targets. The formulas above ensure that every actual original step with both quotient lengths >=3 occurs in this finite graph. No bound on actual rank or quotient length is used.

The dependency-free certificate enumerates exactly 5,996 directed edges. Iteratively delete sinks in the induced subgraph and assign their deletion-round as height. Round counts (0 through 7) are
 1334, 495, 83, 26, 251, 15, 90, 10.
All states are deleted; every edge strictly decreases the integer height. Hence at most seven consecutive transitions with all quotient lengths >=3. This is finite exhaustive verification of an all-width endpoint abstraction, not finite-horizon testing of conjectured Lychrel seeds.

## 3. Quotient lengths 1 and 2

Every small quotient must be handled without assuming it remains in the originally chosen rank.

For m>=2, U=1 is already a palindrome; U=2 or 3 maps to same-rank quotient 11, then 110. U=10 also maps to 11. Full U=h0 with h>=2 cannot have any next quaternary representation by the constant coefficient and actual units argument. If U=ht with both digits positive, source width is full and a1=0, so the constant coefficient forces t>=h even if the next rank is 1. The actual formula at the original rank is U_next=110+9(h-t). Thus t=h maps to 110, t=h+1 maps to 101 (palindrome at m=2, and next quotient 1100 for m>=3). Both 110 and 1100 are full sources ending in zero and exclude any next quaternary representation at any rank by the constant coefficient. The only remaining case t=h+2 is U=13. The next actual integer is 92*(10^m-1), whose rank-1 quotient is 92*[m]_10=10^(m+1)+2*[m]_10-10, with decimal digits 10 followed by m-2 twos followed by 12. It is a short rank-1 source with h=1,p=0,t=2,q=1,e2=0. Thus P0=-3+2*[r=1]. At r=1 the self-step rigidity forces eta=0, so P<0. At r>=2 eta<=1 still gives P<0. These high first/second equations hold for even a singleton target if absent second digit is interpreted as zero (the degree and coefficient bounds do not require target length >=3). Hence no next quaternary representation.

For m=1, the small finite arithmetic cases are:
 U=1,11: n already palindrome.
 U=2,3,10: n -> 99 palindrome.
 U=12,23: n -> 909 palindrome.
 U=13: n -> 828 palindrome.
 U=21,32: n -> 1170 -> 1881 palindrome.
 U=22,33: n -> 1089 -> 10890 =99*110, terminal by the constant coefficient.
 U=20,30,31: next n is respectively 261,342,1251; direct divisibility by 9,99,999 (larger ranks exceed these n) gives no quaternary quotient.

Thus after first encountering a short quotient, at most two additional safe transitions are possible, independent of re-ranking. Combining seven long-to-long edges, one transition to a short quotient, and at most two subsequent edges gives total <=10.

## 4. Verification and next direction

Actual arithmetic cross-check: 157,312 sources, including all quaternary quotient lengths 3..7 and ranks 1..9, plus 10,000 seeded variable-rank/length random sources; all 44,219 admissible long target edges included in graph. These simulations are sanity checks, not the graph coverage proof.

This excludes every rank-1 or higher rank renewal confined to digits 0..3 at all physical epochs. A construction must use digits >=4 or intermediate states outside the factor representation. It does NOT rule out such nonlinear wider-alphabet role switches or prove nonexistence of Lychrel seeds. No positive finite seed or bounded-root arbitrary-horizon construction obtained. The finite certificate is Python-verified, not Lean-checked; the local environment lacks Lean 4.19. No schedules created or modified.
