# Exact anti-periodic rational-ray splicing and precision debt

Independent analytic checkpoint, 2026-12-31 Pacific. The #965 source SHA a84674e62b4ed0fca9eb4c2a5913ac66973d1fe2 returned HTTP 422. This is not an existence proof or Lean-checked result. Original integer reverse-and-add is unchanged.

## Pure block identity

Let n>=1, D=10^n+1, p=2n. rev_w reverses exactly w padded decimal digits. For 0<q<D define rho(q)=10^n-rev_n(q-1); use rho(0)=0 and rho(D)=D for tagged constant tails. The p-digit repetend of q/D is (10^n-1)q, with complementary n-digit halves q-1 and 10^n-q. Reversal gives (10^n-1)rho(q). Hence rho is an involution and conjugates rotation by m to rotation by -m:
    
    rho(10^m q mod D) = 10^(-m) rho(q) mod D.

For s=10^m q mod D in 1,...,D-1, the first m digits of q/D have value M=(10^m q-s)/D. Reading these digits backward is the first m digits of the reversed periodic word at phase rho(s), whose remaining phase after m digits is rho(q). Thus
    
    rev_m(M)=(10^m rho(s)-rho(q))/D.                 (1)

For tagged q=s=0 or q=s=D this follows directly (all 0 or all 9).

Let J reflect real fractional digit strings into 10-adic digit strings (first real digit becomes units digit). Summing a geometric series gives J(q/D)=-rho(q)/D and J^-1(-q/D)=rho(q)/D. J must act on tagged expansions in the terminating case.

## Exact finite-width realization, including ambiguous carries

Take h,k>=0, 0<=U<10^h, 0<=u<10^k and interior q,s. Write

    X=(U+q/D)/10^h,         Y=u-10^k s/D,
    Z=J^-1(Y)=(rev_k(u)+rho(s)/D)/10^k,
    W=J(X)=rev_h(U)-10^h rho(q)/D.

For L>=h+k let m=L-h-k. N=10^L X+Y is integral iff s=10^m q mod D. Then exactly

    N=U*10^(m+k)+M*10^k+u,    M=(10^m q-s)/D, 0<=M<10^m.

This is the padded h-digit cap U, m-digit stock M and k-digit cap u. Reversing the three blocks using (1) yields

    rev_L(N)=10^L Z+W.                              (2)

The first L-k digits of N agree with X; the first L-h digits of its padded reversal agree with Z. If X>=1/10 and L>=k+max(h,1), N has exactly L digits. Trailing zeros cause no issue because padded reversal and ordinary integer reversal agree numerically.

For q,s in {0,D}, modular integrality alone cannot distinguish the 0 and 9 tails. If q=s, the same proof applies. If q=0,s=D, provisional M=-1; if q=D,s=0, M=10^m. These are precisely the cross-cap borrow and carry. For 0<X<1, repair by retagging high (U,0)->(U-1,D) or (U,D)->(U+1,0), respectively. The high cap remains in range, X stays identical, and the tags now match. Use the repaired tag in W=J(X). This handles terminating expansion ambiguity; J is not a single-valued function of a terminating real without its tag.

## Exact conditional all-time criterion

Use interior tails henceforth. At each clock take S=X+Z, V=Y+W. Let g=0 if S<1 else 1, X'=S/10^g, Y'=V, L'=L+g. If X>=1/10, both X and X' are in [1/10,1). Equation (2) gives the exact equality

    10^(L+g) X'+Y'=N+rev_L(N).                       (3)

The choice of g is certified as the actual width increment by the NEXT splice and leading-digit guard, rather than by assuming a low correction cannot cross a boundary.

Let h_t be minimal with D*10^h*X_t integral; k_t be minimal such that Y_t=u-10^k s/D with padded u and interior s. The minimal real cap depth of Z_t is k_t: reflection of a shorter representation in either direction would shorten the other. Put H_t=max(h_t,k_t), G_t=sum_{i<t}g_i. For X_t!=Z_t let ell_t be their common initial digit count. After H_t digits, both are purely periodic; the next n digits identify each tail since floor(10^n q/D)=q-1. Thus ell_t<=H_t+n-1. For fitting width L>=H+ell+1, the actual words differ, by the prefix agreement in (2). If X=Z then Y=W and the words coincide for all fitting widths. Consequently L>=2H+n makes palindrome equivalence exactly X=Z.

Suppose an infinite abstract orbit has interior tails, X_t>=1/10, X_t!=Z_t, and initial phase L_* modulo p with 10^L X_0+Y_0 integral for large L in that phase. If

    B_* = sup_t [max(k_t+max(h_t,1), H_t+ell_t+1)-G_t] < infinity,  (4)

then choose L0>=max(1,B_*) in phase L_* and N0=10^L0 X0+Y0. Induction using the splice lemma, (3), and the next width guard proves exact ordinary reverse-add, true width L0+G_t, actual center, carries and nonpalindromicity at every clock. This is a genuine finite positive seed conditional on (4), not a variable-root argument. Initial phase check is s=10^(L0-h0-k0)q mod D. No orbit satisfying (4) is established here.

## Exact precision debt and quantitative necessary recharge

For Y=B/D, B nonzero modulo D, put s_j=(-10^(-j)B) mod D in 1,...,D-1. Its minimal low cap depth is exactly

    k=min{j>=0: 0<=B+10^j s_j<D*10^j}.               (5)

Indeed u=(B+10^j s_j)/D is the unique possible padded cap. In particular |B|<10^j implies k<=j; any fitting cap implies |Y|<10^k.

At a clock let A=D*10^H*(X+Z) (positive integer), c=min(H+g,v_10(A)), where v_10 counts factors of 10. Exact normalization gives

    h'=H+g-c.                                      (6)

If h!=k then the numerator of the deeper minimal cap is nonzero mod 10 and the other is divisible by 10. Hence c=0. Positive cancellation occurs only at equal cap depths (possibly h=k=0, g=1).

Define clean stock delta=L-h-k. Direct substitution gives

    delta'-delta=min(h,k)-k'+c.                     (7)

With E_t=sum_{i<t}(k_{i+1}-min(h_i,k_i)-c_i), we have delta_t=delta_0-E_t. The exact sufficient resource bound for (4) is

    sup_t [E_t+max(0,1-h_t,ell_t+1-min(h_t,k_t))] < infinity.        (8)

Choose delta_0 large enough in the required phase. Width growth itself cancels completely out of (7). Thus a nonperiodic cap law must control cancellation debt, not merely show that L grows.

**Necessary recharge rate.** Let C_t=sum_{i<t}c_i. Since W_t=Y_{t+1}-Y_t,

    |D W_t| < D(10^k_t+10^k_{t+1})
            < 10^(max(k_t,k_{t+1})+n+1).

Apply (5) to W_t=J(X_t) to obtain

    h_t<=max(k_t,k_{t+1})+n+1.                      (9)

If the clean splice fits at t,t+1 and k_t>=h_t-(n+1), then 2h_t<=L_t+n+1. Otherwise (9) gives k_{t+1}>=h_t-(n+1); by (6), h_{t+1}>=h_t+g_t-c_t. Hence in either case 2h_t<=L_t+n+1+c_t. Summing (6),

    h_t=h0+G_t+sum_{i<t}(k_i-h_i)_+-C_t.

Substitute L_t=L0+G_t to obtain

    2C_t+c_t >= G_t+2h0-L0-n-1
                 +2 sum_{i<t}(k_i-h_i)_+.          (10)

In particular C_{t+1}>=(G_t+2h0-L0-n-1)/2. Any genuine positive reverse-add orbit grows strictly, so G_t diverges. Therefore an all-time clean-splice interior orbit must have infinitely many equal-depth cancellation events, with cumulative cancellation at least half of width growth up to an additive constant. Eventual absence of such cancellations is impossible even in a nonperiodic exterior. This only obstructs a restricted class of ray realizations.

For an exact recurring exterior cycle a second necessary condition is sum_cycle J(X_t)=0, because Y must return exactly. In particular no such cycle has all high caps of depth zero: J(X_t)=-rho(q_t)/D<0. Residue return alone is insufficient.

## Verification and next target

Local deterministic Python exact integer/Fraction tests passed: 7530 pure-block identities, 25000 interior splices, 5000 terminating carry/borrow retags, 20205 actual-step precision-debt identities, including (9) and the one-step inequality used in (10). No Lean or Lake executable was available; no checked Lean claim. Next target: constructive phase-compatible abstract orbit with equal-depth cancellation recharge (10), bounded adjusted debt (8), and X_t!=Z_t at all clocks. Finite prefixes are not existence certificates.
