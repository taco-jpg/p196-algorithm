# Signed scalar-ray frontier pruning and cap balance

Status: PAPER PROOF, independently exercised by finite integer checks, not Lean-kernel verified. No decimal existence witness is supplied. This note uses the original physical decimal carry and reversal, and the signed scalar-ray split of the adjacent ScalarRayOverlap/ScalarRayVirtual checkpoints. It does not assume a periodic clock, spatial period, equal cap lengths, or nonnegative deviations. It concerns *eventually scalar, individually physical* leading/trailing rays, not arbitrary virtual overlapping arrays that may have nonphysical individual digits.

## Definitions

At time t let the two rays a_j (leading end), b_j (trailing end), j>=0, have digits in 0..9, a_0>0, and both equal r outside a finite set. Let q_j=a_j+b_j, e=floor(2r/10), sigma=1-2e, r'=2r-9e, d_j=q_j-2r. The exact low carry c_0=0, c_(j+1)=floor((q_j+c_j)/10). The exact high carry h_j=floor((q_j+h_(j+1))/10), with h_j=e sufficiently far out. Both are bits, eventually e; g=h_0 is the true growth bit. Write l_j=c_j-e, z_j=h_j-e. All relative carries belong to {0,sigma}. The output deviations before the high shift are

    U_j=d_j+l_j-10*l_(j+1)
    V_j=d_j+z_(j+1)-10*z_j.

At F (g=0) the new rays are r'+U_j and r'+V_j. At G (g=1) the new high ray starts with 1 and has r'+V_(j-1) for j>=1; the low ray is unchanged by the shift. In particular

    d'_j = 2*d_j+l_j-10*l_(j+1)+z_(j+1)-10*z_j       (F)
    d'_j = d_j+d_(j-1)+l_j-10*l_(j+1)+z_j-10*z_(j-1) (G,j>=1).

The G head is q'_0=1+(q_0 mod 10). These are exact ordinary column operations, not modulo-9 replacements.

Let m=0 for the all-scalar q ray, otherwise m=1+max{j:d_j != 0}. Let k,p be the analogous support lengths of the individual high and low digit deviations. Thus m<=max(k,p). Every output has k',p'<=m+1, since beyond depth m both relative carries and input deviations vanish (including the high shift).

The local construction embeds in a genuine finite number whenever the actual width L is sufficiently large, e.g. L>=2*max(k,p)+2 and L>=2*m+2: there are two scalar center columns or more; both directions of carry meet there at e. Exact input and output digits are the corresponding ends of the finite number; leading digit is positive, growth is g, and the physical width is L+g. For every t, a sufficiently large *fixed* starting width works if 2*m_t-G_t and the finite initial individual cap lengths are uniformly bounded, where G_t=sum_{s<t}g_s. Indeed the output support bound gives 2*max(k_(t+1),p_(t+1))<=2*m_t+2. Increase the fixed L_0 to meet all these inequalities. No padding changes the real reversal because leading positivity is maintained; the scalar gap is part of the actual number. Palindrome iff the two rays agree at every depth. This last condition still needs an all-time proof.

## Exact F radius

For m>0, the F output at depth m is d'_m=l_m. If l_m!=0, m'=m+1. If l_m=0, then z_(m-1)=0: the far high input is e, and any q_(m-1) forcing a nonbaseline high carry also forces the same nonbaseline low carry irrespective of its incoming bit. Therefore d'_(m-1)=2*d_(m-1)+l_(m-1), nonzero because d_(m-1) is a nonzero integer and |l|<=1. Thus

    m'=m+[l_m!=0]  (F).

For m=0 on an F clock necessarily e=0 and the same law holds (l_0=0). In particular F never reduces the paired frontier.

## Exact neutral-tail G pruning (1<=r<=8)

Call d_j neutral if d_j is 0 or 9*sigma. Let N=0 if every d is neutral, otherwise N=1+max{j:d_j is nonneutral}. Let H=m-N.

For any M>=1,

    (forall j>=M, d'_j=0) iff (forall j>=M-1, d_j is neutral).

Proof, backward from the eventually scalar tail. Suppose d'_j=0 and the already-known downstream relation is d_j=9*z_j and l_(j+1)=z_j. The G equation reduces to

    d_(j-1)+l_j-10*z_(j-1)=0.

Put x=d_(j-1), A=l_j, B=z_(j-1). Necessarily A=B: if not, for e=0 the two possibilities (A,B)=(0,1),(1,0) give x=10,-1 respectively. In the first case q_(j-1)>=10 forces low carry 1, contrary to A=0; in the second q_(j-1)<=7 forces low carry 0, contrary to A=1. For e=1 the two possibilities (A,B)=(-1,0),(0,-1) give x=1,-10, forcing low carry 1,0 respectively, again contrary to A. So x=9*B and l_j=B. Inducting downward proves necessity.

For sufficiency, both q=2r and q=2r+9*sigma force their respective carries regardless of incoming bit: these values lie strictly on opposite sides of 9 for 1<=r<=8. Therefore whenever d_i is neutral, l_(i+1)=z_i=d_i/9. Substitution proves d'_j=0 for j>=M. In fact on this tail, writing B_i=d_i/9,

    U_j=B_(j-1)-B_j, V_(j-1)=B_j-B_(j-1)  (j>=M).

This is a signed, exact erasure of an arbitrary binary neutral tail; individual cap deviations are opposite, not individually erased. Thus max(1,m')=N+1. If N>0, m'=N+1. If N=0, on a G clock q_0 is the high-carry-forcing member of the neutral alphabet. Directly q'_0=r' and q'_j=2r' for j>=1. As r' is in 1..8, m'=1. Consequently the exact formula on every G clock in these phases is

    m'=m+1-H.

If H>0, d_(m-1)=9*sigma, B_m=0. At j=m the individual output deviations are U_m=sigma and V_(m-1)=-sigma. Hence **k'=p'=m+1** and this output is rigorously nonpalindromic. The physical cap cost is paid one clock *before* the pruned paired radius can reduce that cost.

For r=0 or r=9, the same necessity argument applies at the outermost deviation. But d_(m-1)=9*sigma would make q_(m-1)=9 and its incoming high carry e forces z_(m-1)=0, a contradiction. Thus for m>0 every G clock gives m'=m+1, without pruning. F still obeys the formula above.

## Exact uniform cap-balance characterization

For 1<=r_0<=8 (so every phase remains in that range), consider any infinite exact ray trajectory with true growth bits g_t and G_t=sum_{s<t}g_s. Then

    sup_t (k_t+p_t-G_t) < infinity
      iff
    sup_t (2*m_t-G_t) < infinity.

Sufficiency follows immediately from k_(t+1),p_(t+1)<=m_t+1, and the initial caps are finite.

Necessity: assume k_t+p_t-G_t<=C. At a G pruning clock t (H_t>0), the previous section gives 2*m_t+2-G_(t+1)<=C, hence 2*m_t-G_t<=C-1. Between these clocks the quantity 2*m-G is nondecreasing (F increases or stays, ordinary G increases by 1). If infinitely many pruning clocks occur, every t is bounded by its next pruning clock.

If G_t is bounded, m_t<=G_t+C is already enough. Otherwise suppose there are finitely many pruning clocks. After the last, m_t-G_t is nondecreasing, with F expansions increasing it by one; it is bounded above by C. Thus eventually F never expands and m_t=G_t+D for some fixed integer D, tending to infinity. At sufficiently large t, two output caps of lengths at least m_t would violate the assumed bound. Write d=d_(m-1), A=l_m, B=z_(m-1).

- F: A=0, hence B=0. The high deviation at m-1 is d!=0. To keep the low cap short one must have d+l_(m-1)=0, so d=-sigma (nonzero), and the next frontier value is 2d+l_(m-1)=d.
- G with A=0: again B=0; the high shifted deviation at m is d!=0. The low deviation at m-1 must vanish, again requiring d=-sigma, and the next frontier value is d.
- G with A!=0: the low deviation at m is A. The high shifted deviation at m must vanish, so d=10B. Thus B=A=sigma, d=10*sigma, and the next frontier value is A=sigma.

After at most one exceptional G of the last type, the nonzero frontier value is a fixed +/-1 for all subsequent clocks and must be -sigma at each. But r'=2r-9e cycles among {1,2,4,8,7,5} or {3,6}, so sigma takes both signs infinitely often. Contradiction. This also rules out the hypothetical finite-pruning tail. QED.

For r_0=0 or9 with nonempty paired deviations, no pruning ever occurs. The same last argument rules out bounded cap surplus under unbounded growth; in these phases every deviation is of sign sigma, so the required -sigma frontier is impossible. If m_0=0 the actual positive physical state with r=9 is all nines and palindromic; r=0 is not a positive seed. Thus neither fixed scalar phase can provide an all-time safe bounded-surplus construction in this physical separated-ray class.

## Weighted resource law

Define E_F(T) as the number of F clocks t<T for which l_(m_t)!=0, and P(T)=sum_{t<T,g_t=1}H_t. Telescoping the exact F and G laws gives

    m_T = m_0 + G_T + E_F(T) - P(T),
    2*m_T-G_T = 2*m_0+G_T+2*E_F(T)-2*P(T).

Consequently cap balance is equivalent to the single signed resource requirement

    P(T) >= G_T/2 + E_F(T) - C0  for all T,

for some fixed constant C0. This reduces the growing-precision problem to a cumulative lower bound on *actual neutral suffix erasure*, including the unavoidable F carry expansion cost. Merely making arbitrary long safe timers, or observing individual G annihilation, does not discharge it.

There is a useful exact generation restriction. If a G clock has H=0 and m>0, its new frontier cannot be neutral: at the old frontier with far high carry e, either A=B=0, A=B=sigma, or A=sigma,B=0 (the q=9 case). The new d is respectively d, d-9*sigma, or 9-2r+sigma. None can be 0 or +/-9 for nonneutral d and 1<=r<=8 (the first two use the allowed range -2r..18-2r). So consecutive pruning cannot begin just after an ordinary G. A G which *does* prune can generate a new neutral frontier only when the last nonneutral q is 9 and its incoming high and low carries differ, specifically at r=4->8 or r=5->1; the proof is the same three-way calculation with A and B possibly unequal. The remaining possible mismatch A=0,B=sigma gives 9-2r-10*sigma, which is neutral only at those two phases. This is a useful local obstruction to a simple periodic signed-stock regeneration schedule.

A flat output is palindromic iff all carries vanish: U_j=V_j implies l_j-z_(j+1)=10*(l_(j+1)-z_j), forcing both differences to be zero; consequently l_j=l_(j+2), and eventual zero forces every relative carry zero. Since l_0=-e this means e=0 and all actual carries 0. Conversely those carry conditions give equal rays. Therefore on F it suffices that e=1 or some q_j>=10. On G, any actual H>0 pruning automatically proves nonpalindromicity as above; ordinary G requires separate safety.

## Reproducible checks and scope

Independent integer simulation used the actual divmod carry in both directions with two scalar columns beyond the paired support, tested every r=0..9 and all q prefix words of length 0..3 with q_0>0 (or nonzero scalar), plus 25,000 pseudorandom prefixes of length 1..60 (Python Random seed 196). Total 93,589 cases passed F radius, G radius, exact equal-cap/opposite-deviation pruning, no neutral frontier after ordinary G, and full-neutral G head assertions. This is a diagnostic, not the proof of the unbounded statements.

Complete neutral G pruning (N=0) always returns to q=[r'] with scalar background 2*r'. For r'=1..4 the next clock is flat and palindromic; the following exact finite ray traces show the same for r'=5,6,7:
- (5,[5]) F -> (1,[11,1]) G -> (2,[2,3,3]) F -> palindrome.
- (6,[6]) F -> (3,[13,5]) G -> (6,[4,9,11]) F -> (3,[9,9,3]) F -> palindrome.
- (7,[7]) F -> (5,[15,9]) G -> (1,[6,6,1]) F -> palindrome.
The r'=8 case is not excluded by this argument. These finite traces assume sufficient physical scalar gap, not arbitrary overlapping virtual rays.

Next construction obligation: exhibit a genuine finite initial ray with all-time resource P(T)-E_F(T)-G_T/2 bounded below and all-time safety. The derived characterization does not supply such a ray or a Lychrel seed; arbitrary signed overlapping virtual arrays are not excluded. No assertion of Lean verification or existence.


## Follow-up: exact arbitrary binary F-to-G stock parametrization

This is an additional analytic result, not a repeated macro scan. Suppose 1<=r<=8 and r'=2r-9e, with e'=floor(2r'/10), sigma'=1-2e'. On a flat clock, the output q'_j is neutral relative to r' iff q'_j=2r'+9*sigma'*n_j for n_j in {0,1}. Consider a whole suffix j>=M of such output.

No input q_j on that suffix can equal 9: the two digits produced by q=9 with incoming bits are each 0 or 9, so their sum is 0,9,18, none of which is in the neutral alphabet for 1<=r'<=8. Hence both outgoing carries at each such column equal the same forced bit, h_j=c_(j+1). In particular the high incoming carry h_(j+1)=c_(j+2). The exact F paired-output equation gives

    2*q_j + c_j + c_(j+2) - 20*c_(j+1) = 2*r' + 9*sigma'*n_j.

Reducing this *exact equality* mod 2 yields n_j = c_j XOR c_(j+2). Solving gives the full parameterization

    q_j = 10*c_(j+1) + r'
          + (9*sigma'*(c_j XOR c_(j+2)) - c_j - c_(j+2))/2.

Equivalently, writing a=c_(j+1), the last two terms are
- r' if c_j=c_(j+2)=0;
- r'-1 if c_j=c_(j+2)=1;
- r'+4 if the endpoint bits differ and sigma'=+1;
- r'-5 if the endpoint bits differ and sigma'=-1.

All four alternatives lie in 0..8: for the third, 1<=r'<=4; for the fourth, 5<=r'<=8. Thus q_j lies in 10*a + {0,...,8}. It is a valid pair coefficient and forces precisely a in both carry directions. This proves the converse: an arbitrary binary carry word c on the suffix, eventually equal to e, gives a genuine eventually scalar input suffix with precisely the stated neutral F output. Its far input q=10e+r'-e=2r is the correct original scalar. At the inner boundary the specified c_M and h_M=c_(M+1) must of course match the true prefix; a global F clock still requires h_0=0.

Moreover n_j=c_j XOR c_(j+2) determines c uniquely with its eventual boundary e: reconstruct backwards as c_j=n_j XOR c_(j+2). A finite n word has arbitrary nonperiodic contents, with no artificial carry padding. On a subsequent genuine G clock the exact neutral-tail theorem erases all paired deviations at j>=M+1. The construction is a two-clock arbitrary binary stock eraser, not a stock emitter. An actual indefinite regeneration law, a compatible prefix selecting the required clocks, and the uniform resource inequality remain missing.

The last observation makes the outstanding recurrence particularly concrete: one must produce new forced-bit triples realizing this inverse formula before enough F-to-G contacts (or use the exceptional G-to-G phase transitions). This is a stronger condition than treating +/-9 positions as independent possible digits. Neither a finite erasure nor the inverse parameterization is an all-time seed.
