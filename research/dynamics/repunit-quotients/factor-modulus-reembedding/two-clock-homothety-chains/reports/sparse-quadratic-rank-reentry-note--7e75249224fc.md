# CORRECTION — the 18-state no-return claim below is withdrawn

The previous top/constant recurrence omitted a genuine constant from reversing a borrowed middle block (epsilon=1). It is not a sound obstruction. Keep the prior record only as an explicitly invalid audit; do not use its 18-state count as a proof.

For separated **integer** coefficients n=a X²+b X+c, let chi=[c<0], epsilon=[b−chi<0], H=a−epsilon, d=digits(H)>0. Normalized literal blocks are H | (b−chi+epsilon X) | (c+chi X). Reverse each at its actual padded width. For c≠0 define K_c=R_e(c)/10^e if c>0, or 1−R_e(−c−1)/10^e if c<0, where e is the relevant finite digit width (and zero has scaled reverse0). Similarly K_m for b−chi with its sign. Then exact leading and constant update is

a'=a+10^d K_c,
b'=b+10^d(K_m−chi),
c'=c+R_d(H)−epsilon·10^d.

The missing last term occurs because a borrowed middle block X−1−(chi−b−1) reverses to X−1 minus the reversal of the padded small subtrahend. This term invalidates the previously assumed monotonicity of c (both signs may change), the finite negative-only search, and any general positive-tail monotonic argument. For a final cancellation c'=0 with c≠0 and integer separated cap, the sign constraints still imply a'=11·10^(d−1): if c<0 then epsilon=0 and -c=R_d(H); if c>0 then epsilon=1 and c=10^d−R_d(H). In either case use the no-borrow adjacent reversal identity. This is a necessary leading reset only, NOT a no-return theorem. A complete corrected graph with concrete affine b/width guards has not been performed.

--- 

## Withdrawn original note (historical record only)
# Scoped sparse quadratic literal rank reentry obstruction

This concerns exact separated fixed-coefficient macro N=A X²−B X, X=10^p, to the literal next rank N'=100A X²−10B X, for all sufficiently large p. A is a fixed positive integer and B a fixed positive terminating decimal; intermediate coefficients are fixed separated constants. This is NOT a folded alias obstruction, variable coefficient theorem, or general Lychrel result.

Write a current row a X²+b X+c with c<0, and let top a_top=a−epsilon (epsilon=0 for positive middle,1 when the negative low field borrows from the top across a nonpositive middle). Let d=digits(a_top). Ordinary reversal of low complement and actual leading cap gives exact leading/constant recurrence
a'=a+10^d−rev_d(-c−1), c'=c+rev_d(a_top)
whenever the small constant is within d padded places. The rest of the separated field contributes only to b'. Positive c remains positive, so no later trailingzero return; a strictly increases while c<0.

At the initial trailingzero source the true high cap is A−1 (d0=digits(A−1), A>1); first reversal gives a1=A, c1=−(10^d0−rev_d0(A−1)), nonzero negative. For a negative-to-zero final step, -c=rev_d(a_top), so its last decimal digit is the nonzero leading digit of a_top. Reversing -c−1 simply subtracts 10^(d−1), giving a'=11*10^(d−1)+epsilon. For the required literal leading 100A, epsilon=0 and d=d0+1; hence A=11*10^(d0−2), d0>=2. A=1 is a degenerate empty high cap: first c=-1 then a=2, then a=12, etc., and cannot satisfy the corresponding final leading form100. If final step already had c=0, leading unchanged, so any prior return can be considered first. For d0>=3, c1=-99, all leading caps stay multiples of10^(d0−2) and any borrowed high cap ends9, reversing to >99 hence c'>0. The only remaining negative path is scaled (11,-99)->(22,-88)->(44,-66)->(88,-22)->positive, no zero return.

For the single remaining d0=2,A=11 branch, an exhaustive necessary graph includes BOTH choices of epsilon at each state (even impossible middle signs allowed), retaining c<0,a<=1100 and testing all c=0 edges. Starting (11,-99), exact reachable edges:
(11,-99)->(22,-88),(22,-98);
(22,-88)->(44,-66),(44,-76);
(22,-98)->(43,-76),(43,-86);
(44,-66)->(88,-22),(88,-32);
(44,-76)->(87,-32),(87,-42);
(43,-76)->(86,-42),(86,-52);
(43,-86)->(85,-52),(85,-62);
(85,-52)->(170,-4);
(85,-62)->(169,-4),(169,-14).
18 states,17 edges, max depth4, and ZERO c=0 endpoints even at any leading value. Thus no intermediate trailingzero restart or target1100, and no choice of actual middle affine field B can produce one. The finite projection is complete under the stated structural assumptions; no coefficient/period/digit-width expansion.


## Corrected direct literal checks (independent)
Nineteen integer triples (p,a,b,c):
(5,11,-33,-99), (6,11,33,-99), (7,11,0,-99), (5,11,-33,99), (6,11,33,99), (7,11,0,99), (5,11,-33,0), (6,11,33,0), (7,11,0,0), (5,100,-10,-1), (6,100,0,-1), (7,100,10,-1), (5,6,-1234,-98), (6,6,1234,-98), (7,6,-1234,98), (5,19,45,1234), (6,19,-45,1234), (7,19,45,-1234), (5,19,-45,-1234).
For each, form X=10^p, literal n=aX²+bX+c and rev(n). Verify equality to the corrected padded-block reverse
rev_p(c+chi X)·10^d X + rev_p(b−chi+epsilon X)·10^d + rev(H).
Also evaluate the corrected signed coefficient expansion; all19 passed exact BigInt equality. Direct falsifier to old sign rule: (a,b,c)=(11,−33,−99), p=5, has c'=-198 (not -98); (11,−33,99) gives c'=0. All four sign categories, actual zeros and a=100 top width boundary included.

The outer-cap formula extends to a fixed terminating decimal a=alpha/10^u (actual full leading cap H=alpha−epsilon, digit width d+u where d=digits(H)−u). The corrected c' = c+rev(H)−epsilon·10^(d+u), because reversing the full leading digit cap includes its fractional digits. The leading increment remains 10^d K_c. Tested eight independent (alpha,u,b_n,v,c) cases with b=b_n/10^v:
(113,1,-33,0,-99), (113,1,33,0,-99), (1011,2,-7,1,99), (1011,2,7,1,-99), (1100,2,-33,1,99), (551,1,-1234,2,0), (100,1,-7,1,9), (100,1,7,1,-9).
At p=12,13, literal original additions satisfy both predicted outer coefficients with one common middle coefficient, by exact cross-multiplication; all8 PASS. The corrected necessary cancellation reset is compatible with this scaled leading cap, but the previous negative-only graph remains withdrawn. No corrected all-time rank-reentry obstruction or solution is claimed.


## Replacement analytic obstruction (the old graph remains withdrawn)

Scope: literal fixed-coefficient separated quadratic N=A X²−B X, A positive integer, B positive terminating decimal, X=10^p, a fixed finite macro valid for all sufficiently large p, target exactly100A X²−10B X. Intermediate a,b are terminating decimals, c integer; all coefficient lengths fixed independently of p. Not a same-next/folded-alias obstruction.

Write a=A_s/10^u, b=B_s/10^v. If c<0 and b<=0, write b=−M/10^v, c=−C, M>=0,C>0. Exact normalized literal blocks are
H=A_s−1 | 10^(p+v−u)−M−1 | 10^(p−v)−C.
The latter two fields are genuine complements. With h=digits(H), d=h−u, K(z)=rev(z)/10^digits(z) (K(0)=0), direct padded reversal yields
a'=a+10^d(1−K(C−1)),
b'=b−10^(d+v)K(M),
c'=c+rev(H)−10^h.
Therefore b'<=b<=0 and c'<c<0: the all-negative sign trap is genuinely absorbing, even with fractional cap coefficients. This is different from the erroneous original monotonic-increasing-c premise.

At ANY negative-to-zero or positive-to-zero return, the full leading cap H and actual d digits before the decimal scale give a'=11*10^(d−1). Indeed c<0 cancellation forces epsilon0 and -c=rev(H); subtracting1 from -c changes only its units (the nonzero leading digit of H), hence rev(-c−1)=H−10^(h−1). For c>0 cancellation forces epsilon1 and c=10^h−rev(H); digit complement and no-borrow +1 give rev(c)=11*10^(h−1)−1−H. In each case scaling the reversed low cap by 10^(d−h) proves the reset identity. Thus a true literal trailingzero rank-shift target 100A forces A=11T, T=10^(d0−2)≥1, where d0 is the initial true leading-cap width. A=1/power-of-ten edge cases cannot equal the reset leading form. If c remains0 after its last genuine cancellation, a does not change, so considering the cancellation suffices.

For this A=11T, the initial trailingzero row has c1=−99, a1=11T. If middle b becomes nonpositive while c<0, the sign trap excludes every future zero. Otherwise the exact unborrowed trajectory of outer coefficients is
(11T,−99) → (22T,−88) → (44T,−66) → (88T,−22) → (176T,66).
No intermediate c=0. At (176T,66), either middle sign gives a'=836T; c'=737 in unborrowed normalization or −363 in borrowed normalization. For either c sign the following leading increment is exactly737T (reverse737, or complement reverse362). Therefore a''=1573T>1100T=target, before any possible zero return with the required leading coefficient. Since a never decreases, no fixed-coefficient literal rank macro of this restricted quadratic family exists. This corrected argument does NOT rely on the old 18-state graph.

Direct validation of replacement identities:
- Six independent all-negative seeds (A_s,u,M,v,C)=(11,0,7,0,99),(113,1,33,0,99),(1011,2,123,2,1234),(19,0,0,0,1253),(55,1,1234,3,9),(100,0,1,2,1). At fixed p=100, iterating the exact displayed fractional trap for five clocks each (30 actual literal checks) gives identical n+rev values and every sign/leading monotonic condition holds.
- Thirty exact two-rank outer-coefficient checks: T=1,10,1000, each four unborrowed edges above (middle b=0.1), both signs b=±0.1 at a=176T,c66, and both signs b=±0.1 at a=836T,c=737 and−363. Evaluate literal n+rev at p=20,21 and require predicted a',c' leave a single common middle coefficient by cross-multiplication. All30 match.
- Five additional cancellation checks with (A_s,u,b_n,v)=(237,1,1,1),(237,1,-1,1),(1100,2,-33,1),(9012,3,1,0),(100,1,-1,0); b=b_n/10^v, epsilon=[b<0], H=A_s−epsilon, set c=-rev(H) for epsilon0 or c=10^digits(H)−rev(H) for epsilon1. All five literal two-rank checks give c'=0 and a'=11*10^(d−1). Total replacement check counts 30+35, zero disagreements.

This replacement is an analytic sign/leading-cap obstruction with narrowly stated separation assumptions. It does not establish a finite root or constrain nonliteral same-next/rank aliases.
