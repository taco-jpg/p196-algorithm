# Adaptive bounded affine doubling coalescence, equal-width obstruction

Suppose an infinite positive integer sequence n_0,n_1,... has n_(t+1)=2n_t+d_t, |d_t|≤9, and original decimal f(n_(t+1))=f²(n_t), with true decimal widths of n_(t+1) and f(n_t) equal at each t. This is a tempting exact first-hit descent construction; prove no such infinite sequence exists. No statement about cross-width coalescence, larger correction, or other multipliers.

First f equality implies equal full raw digit-sum polynomials for equal-width inputs: their difference has symmetric coefficients [-18,18]. If nonzero, lowest nonzero coefficient must be divisible10, hence ±10; highest coefficient is same by symmetry, dominates all lower coeffs (≤18Σ10^i<2·10^highest), impossible at decimal10. Also f²(n)≡4n mod9 and f(2n+d)≡4n+2d, so d∈{-9,0,9}.

Let n have width L and digit polynomial P; let C_A be actual reverse-add outgoing carries and C_D signed carries in 2P+d. The latter computed by initial carry d, then ordinary floor normalization, so subsequent c_i^D ∈[-1,2]. Carry differences E=C_D−C_A have coeffs [-2,2]. For no true growth, both outputs have width L, final carry0, E padded L−1; raw equality gives
d(1+z^(L−1))+(z−10)E+(1−10z)rev_(L−1)E=0.
Every interior coefficient i=1..L−2 obeys E_(i−1)+E_(L−2−i)=10(E_i+E_(L−1−i)); LHS magnitude≤4, so both sides0. At constant d−10E0+E_(L−2)=0. If d=±9, then E0=E_(L−2)=±1, and the equalities force E_i alternates ±1 through 0..L−2, requiring L even. For L≥4 choose interior even i=2 and mirrored odd j=L−3. In d+9 case, at every odd position E=-1 plus c_D≥0 forces c_A=1,c_D=0; at every interior even position E=1 and preceding c_D0 forces c_A=0,c_D=1. Thus q_i≤8 (prior c_A1), q_j≥9 (out1), contradict symmetry. In d−9 case, at odd E=1 with preceding even c_D≤0 forces c_A=0,c_D=1; at interior even E=-1 with prior c_D1 forces c_A=1,c_D=0. Therefore q_i≥10 (prior c_A0), q_j≤9 (out0), contradiction. Signed carries of 2n−9 never negative on odd position in this argument because E=1. Hence any late no-growth equal-width step requires d0.

At a growth with 2n+d having leading1 (in particular any sufficiently large source mantissa in a compact interval strictly inside [5,10)), the actual f(n) also leading1, final carry differences E_(L−1)=0. Let S=P−rev_L P. Raw equality gives (1−z)S+d(1+z^L)+(z−10)E+(1−10z)rev_L E=0. Constant coefficient S0+d−10E0=0. With S0=units u−leading h∈[-9,9], h≥1, this yields only:
d0: u=h;
d9: u=h+1 or (h,u)=(9,0);
d−9: u=h−1 (other difference +9 impossible with h≥1).
No need to classify interior growth carry pairs. Rare growth of 2n+9 to leading2 near maximal mantissa is not included here and not needed.

Now f(n_t) strictly increases since f(n_(t+1))=f(f(n_t)) and f(x)>x for positive x. Thus n_t eventually exceeds9. Rebase at such n_0. Exact affine recurrence gives α=n_0+Σ_(t≥0)d_t/2^(t+1)≥n_0−9>0 and |n_t−α2^t|≤9. Decimal mantissas of n_t are therefore dense in any open subinterval of [1,10), by irrationality of log_10 2 and elementary irrational rotation density. Perturbation O(1) is negligible in relative size. All sufficiently late growth sources have even units: after any growth, m≤2·10^L+9, so following step is no-growth at large L; its d0 doubles, making units even until next growth.

Select arbitrarily late n_t mantissa in (6.05,6.20). This step grows and 2n_t+d leading1; source h6 with even units forces u6,d0. After growth mantissa lies (1.21,1.24), units2. Exactly three subsequent no-growth steps (mantissas before them 1.21..1.24,2.42..2.48,4.84..4.96), all d0, leaving mantissa (9.68,9.92), units6. This next growth has m leading1 (far from 10^L), source leading9, even units6, forbidden by outer growth relation (allowed even units only0/8). Contradiction.

Thus no infinite equal-width tiny-correction affine coalescent descent chain, regardless raw payload and arbitrary adaptive d within bound. Only original reverse-add and literal equality used; no finite scan, probability or kernel claim.

## Cross-width completion (same bound on d, remove equal-width assumption)

Actual affine outputs m=2n+d and A=f(n) have widths each L or L+1 for all sufficiently large n. If they differ and f(m)=f(A), shorter input must grow and longer input must not grow, since their output widths agree. Common output leading1. Longer input with no growth has leading output q0+h1 (final carry0), so q0=1,h1=0; its leading digit1, units0, and output last digit1. Shorter input with growth must have raw q0=11 because last output=q0 mod10 and q0≥9. These are exact physical statements.

If m longer, m units0 implies d=0 (d±9 odd cannot cancel even 2n units). Then n units0 or5. At such large n leading h≥5, A shorter/no growth requires n q0≤9, forcing units0. Since A=f(n) F, q0(A)=2h+h1=11, so h5 only. If A longer, its units0 implies q0(n)=10; then shorter m must have q0(m)=11. These are necessary conditions, no sufficiency used.

If m,A same width L, prior F proof forces d0. If same growing width L+1 with m lead1, prior outer growth condition holds. The selected mantissa windows below always keep growth output m lead1; no case near all9 used. Affine sequence still n_t=α2^t+O(1), α>0 as before, mantissas dense.

Choose an arbitrarily late t with x=mantissa(n_t)∈(6.05,6.20). Previous n_(t−1) has same width and mantissa x/2+o(1) ∈(3.025,3.10), leading3. Its target m=n_t has same width as n_(t−1). If previous A also same width, F forced d0, so current units even. If previous A longer, cross-width shorter m must q0(m)=11, giving current units5 (m leading6). These are the only options.

At n_t current m grows; m-longer cross-width would require leading5, impossible leading6. Thus same-width growth m,A lead1. Outer relation gives:
* previous same-width case (even units): u=6,d=0;
* previous cross-width case: u=5,d=−9.
No other values.

Branch1 growth sends mantissa x/5 (1.21,1.24) and units2. Next two no-growth steps at leads1 and2, units2 and4, have q0≤9, so A also F, d0. Then n has mantissa (4.84,4.96), lead4, units8, q0=12, A grows. But m stays same width (doubling yields mantissa9.68..9.92), and shorter m cross-width requires source q0=10, contradiction.

Branch2 growth sends mantissa x/5 and units1. Next three equal-width F at leads1,2,4, units1,2,4, all q0≤9, force d0. We reach mantissa 1.6x∈(9.68,9.92), lead9, units8. m grows, cross-width m-longer impossible lead9, same-width growth requires d−9. Mantissa next 0.32x∈(1.936,1.984), units7. Two equal-width F at leads1,3, units7,4, q≤9, d0, produce mantissa1.28x∈(7.744,7.936), lead7, units8. Growth same-width forces d+9, next mantissa0.256x∈(1.5488,1.5872), units5. Two equal-width F at leads1,3, units5,0, force d0, reach mantissa1.024x∈(6.1952,6.3488), lead6, units0. m grows while A F (q0=6), so m-longer cross-width would require lead5, contradiction.

All displayed interval boundaries have positive margin from integer digit thresholds and growth thresholds; bounded d contributes o(1) relative mantissa over each fixed finite segment at late t. Taking the initial x in a closed subinterval, e.g. [6.06,6.19], makes every category exact at sufficiently large t. Irrational rotation density guarantees such arbitrarily late t.

Hence no infinite actual affine chain n_(t+1)=2n_t+d_t, |d_t|≤9, with f(n_(t+1))=f²(n_t), EVEN allowing equal or cross-width aliases. No inference for larger d, other multipliers, more clocks, or arbitrary samefolded representatives. This is a universal scoped analytic obstruction, not numerical duration evidence.