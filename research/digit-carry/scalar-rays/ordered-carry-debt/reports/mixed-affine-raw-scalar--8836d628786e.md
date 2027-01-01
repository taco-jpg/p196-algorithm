# Unwrapped strict-GF carry debt and exact mixed-growth scalar dynamics

Status: **paper derivation, independent finite arithmetic audit; no Lean compilation or unconditional existence proof.** Original decimal reversal/addition is unchanged. Agent 1040. The verified source consulted on main is research/checkpoints/strict-gf-autonomous-reduced-ray/StrictGFReducedRay.lean, blob be82078422859bfb97cbe464385f28833ea59fc1 (provider StrictGFDeficit blob b2ebe8ea9477ec297519092ebfaa194c4038d7c3). The new contribution is an unwrapped nonnegative carry-debt recurrence and a mixed-clock extension with exact Bad tests. No broad DFA or preimage enumeration is used to infer existence.

## 1. Lossless two-ended raw scalar decoding

Let A be a padded m-digit deficit, B=10^m, m>=1. Let q_i=A_i+A_(m-1-i) be its symmetric raw coefficients (units-first), and Q=sum_i q_i*10^i=A+R_m(A), where R is padded reversal. A single Q with known width determines q uniquely, not necessarily A.

For m>=2, write a=q_0=q_(m-1), r=Q mod10, h=floor(Q/10^(m-1)). All lower coefficients lie in [0,18], so h-a is 0 or 1; also a=r mod10. Of r and r+10 at most one belongs to [0,18] and satisfies 0<=h-a<=1. On a genuine Q exactly one does. Peel both ends by Q_inner=(Q-a(1+10^(m-1)))/10 and recurse at width m-2. At m=1 the sole coefficient is Q; at m=0 require Q=0. This is an exact real/10-adic reconstruction retaining the true center. Conversely a symmetric word in [0,18] with even odd center has a physical deficit A, by splitting ordinary pairs and halving the center.

For a bit beta define the actual carry ledger k_0=beta, k_(i+1)=floor((q_i+k_i)/10), and normalized output y_i=q_i+k_i-10*k_(i+1). Put
    K=sum_i k_(i+1)*10^(m-1-i), V=sum_i k_(i+1)*10^i,
    D=Q-9*K.
Then the digits of D are q_i-9*k_(m-i), in [0,9]: q_i<9 resets to 0, q_i>9 resets to 1, q_i=9 transmits. Thus R_m(D)=Q-9*V, exactly, including oriented 0/9. All quantities are functions of (m,Q,beta); no independently chosen carry or center.

## 2. Unwrapped autonomous strict-GF recurrence

For beta=0 let J=B+11D+2, epsilon=floor(J/(10B)) in {0,1}, A'=J-10B*epsilon. Use the true affine normalization of raw digits of J (width m+1); denote its carry bits e_0=0,...,e_(m+1)=epsilon and H=sum_(i=1)^m e_i*10^(m-i). Digit reversal of the normalization gives
    R_(m+1)(A')=1+11*R_m(D)+2B-99H-10*epsilon.
Proof: carry correction in the reflected value is sum_i e_i*10^(m-i)-10*sum_i e_(i+1)*10^(m-i)=H-10*(10H+epsilon).

Consequently Q'=A'+R_(m+1)(A') satisfies the exact integer identity
    Q' = 22Q+3(B+1)-99L-10(B+1)*epsilon,
    L=H+K+V.
All m digits of L belong to {0,1,2,3}; there are no carries in this sum. Therefore 0<=L<=(B-1)/3. This removes signed orientation debt entirely, rather than assuming mirrored carry equality. The identity is valid even for overflow in the padded affine map. ONLY epsilon=0 represents the next original strict-GF macro. Under strict GF, Q'≡22Q+3(B+1) (mod99).

For x=Q/B and ell=L/B the exact normalized strict update is
    x_next = (22x+3+3/B-99ell)/10.
In a genuine infinite strict-GF orbit, x lies in [0,2), B grows by 10, and telescoping this expansion yields the necessary real carry-debt identity for every t:
    99*sum_(j>=0) (5/11)^j ell_(t+j)
      = 22*x_t + 11/2 + 22/(7*B_t).
This is a constraint on the actual successive debt digits, not a freely selectable real expansion. It does not give their required 10-adic compatibility automatically. For example ell<=1/33 forever from any t is impossible: the displayed recurrence then expands x by at least 22/10 and has a strictly positive offset 3/(10B), contradicting x<2. The remaining issue is to prove the gate for one compatible finite root, not to choose arbitrary debt masks.

## 3. Exact mixed-growth arithmetic, including the true head

Let an original canonical integer have first digit a in 1..9, last digit b in 0..9, and complemented interior deficit A of width m>=1:
    n=(a+1)*10B-10A-10+b.
Put s=a+b, u=s mod10, beta=1-floor(s/10). The exact next integer is
    n'= (s+2)*10B-10(Q+beta)-10+u.
Use the true deficit carries from section 1 with initial beta. Let c=k_m=floor((Q+beta)/B), T=Q+beta-cB. Then
    n'=(s+2-c)*10B-10T-10+u.

Thus the original clock is F precisely when s+2-c<=10; it is G otherwise. In F:
    m'=m, a'=s+1-c, b'=u, A'=T, s'=2s+1-c.
(The F condition implies s<=9.) In G:
    m'=m+1, a'=1, b'=u, A'=(18-s)B+Q+beta, s'=1+u.
This also handles s=9 growth, with beta=1, and s=9 flat with c=1. Every resulting A' has its stated exact padded width; a' is the true canonical head.

The next raw scalar Q'=A'+R_(m')(A') admits closed affine formulas in Q and D, with D computed at the actual beta:
    G: Q'=(18-s+beta)*(B+1)+11D.
    F: 10Q'=9Q+11D+beta*(B+10)-c*(10B+1).
For G write alpha=18-s. The normalized lower m deficit digits are y_i and the top digit is alpha+c. Reversing gives
    R_(m+1)(A')=alpha+10Q+beta*B-99K
because the top c cancels the endpoint of the carry telescope. Adding A' proves G.
For F, reversal of y within width m gives
    10R_m(A')=10Q+beta*B-99K-c.
Add 10A'=10(Q+beta-cB) and substitute D=Q-9K.
All formulas use exact integer arithmetic and the original clock selection; they do not presume the strict GF guard. Together with the lossless peeling algorithm they are an autonomous arithmetic map on (m,s,Q), including the genuine center.

## 4. Complete actual next-palindrome tests for this scalar state

F: n' is a palindrome iff every deficit raw coefficient q_i>=9.
Proof: let p_i be the original full symmetric pair sums (outer s, interior 18-q_i), and e_i the original addition carries, e_0=e_L=0 for a flat step. The resulting digits are z_i=p_i+e_i-10e_(i+1). If z is palindromic, equality at reflected indices gives
    e_i-e_(L-1-i)=10*(e_(i+1)-e_(L-i)).
All e_i are bits, so both differences vanish. In particular e_1=e_L=0 and e_(i+2)=e_i for i+2<=L. Hence all carries are zero. Conversely zero carries immediately give a palindrome. In F the outer s is <=9; zero carries is exactly 18-q_i<=9 everywhere. In particular Q<B-1 is a sufficient, not necessary, F safety condition. Even for Q>=B-1, one q_i<9 ensures safety.

G: the first digit of n' is 1 and its last digit is u, so a palindrome is impossible except s=11. For s=11, alpha=7,beta=0; it is a palindrome iff A'=R_(m+1)(A'). Substituting the exact G reversal identity gives the equivalent integer test
    11D-2Q = 7(B-1).
This uses actual width, carry and center, not a padded palindrome of the wrong width.

Thus the mixed scalar state supports exact chronological safety even after a strict-GF gate failure; the failure itself is not declared Bad. An all-time finite-root invariant excluding the F and G Bad tests is still missing. This mixed extension is a viable distinct next target rather than an assertion that the strict-GF route succeeds.

## 5. Verification scope

Independent local Python audit (audit.py): 14,478 symmetric raw-word decoding cases through width 6 (including odd nonphysical centers for the decoding-only claim); 99,900 complete original integer reverse-add transitions for all padded deficits of widths 1..3 and every canonical head and last digit; 54,900 growth steps; exact Bad tests agree with decimal reversal for all cases (15,075 flat Bad, 152 growth Bad); 1,110 unwrapped affine identities including overflow. This is a finite algebraic consistency audit, not a survivor scan or an all-time proof. The host has no Lean or Lake executable. No new kernel-check receipt, no acceptance or existence claim.

Next priority: construct an inductive mixed arithmetic class using both exact Bad tests, especially when strict-GF overflow gives s'=16. The unwrapped recurrence makes the nonnegative actual debt digits explicit, but no closed finite-root class was obtained in this iteration.
