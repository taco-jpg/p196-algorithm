# Hybrid Bad-time carry budget: all-width additive obstruction

2027-01-01; Serotine researcher 1066. Original decimal reverse-and-add only. **Paper derivation, not Lean-checked. No existence witness or finite bound on the palindrome visits of any chosen root.** Read the accepted OddDigitMass source 44b194c2d63edfb647d5286594ef1f991f781e97, its foundational definitions, and the existing actual196-mass-records and packed-scalar-doubling-debt checkpoints. The latter already reduce eventual avoidance to finitely many zero-carry clocks; this checkpoint does not claim that reduction as new.

## 1. Exact ordered prefix budget

Let d_i be LSD-first canonical digits, L true width, q_i=d_i+d_(L-1-i), c_0=0, c_(i+1)=floor((q_i+c_i)/10), s_i=q_i+c_i-10c_(i+1), g=c_L. Set l_k=c_k, h_k=c_(L-k), Q_k=sum_(0<=i<k)q_i, A_k=sum_(1<=i<=k)c_i, B_k=sum_(L-k+1<=i<=L)c_i, including Q_0=A_0=B_0=0. The sums of the first k low and high output digits at old width are exactly
    U_k=Q_k-9A_k-l_k,
    V_k=Q_k-9B_k+h_k-g.
For every k<=floor(L/2), the next actual paired prefix has
    F: Q'_k=2Q_k-9(A_k+B_k)+h_k-l_k,
    G: Q'_k=Q_k+Q_(k-1)-9(A_k+B_(k-1))+h_(k-1)-l_k  (k>=1).
The G identity uses the actual new leading 1, not a padded or chosen clock: Q'_k=U_k+1+V_(k-1). These are simultaneous at all cuts, with one true carry word and center, not independent budgets. A candidate ordered resource must handle the one-cell positional shift and the signed boundary terms. The simple prefix cone max_(k>=1)(Q_k-9k)>0 fails for actual 196 already at age 5 (and repeatedly thereafter); it cannot be inferred merely from nonzero carry count.

## 2. Universal additive local carry-weight no-go (paper theorem)

Let w(q,a,b) be any fixed finite real (in particular integer/rational) weight on legal decimal column triples q in 0..18, a,b in {0,1}, b=floor((q+a)/10). For each actual positive n define
    W(n)=sum_(i=0..L-1) w(q_i,c_i,c_(i+1)).
Suppose W(step(n))>=W(n) for EVERY positive actual n, and W(n)<=0 whenever all q_i<=9 (the exact zero-carry branch). Then W(n)<=0 for EVERY positive n. Therefore no such global additive separator is positive at a finite root, even allowing arbitrary weights on carry-switch interfaces. This excludes a broad class of time-independent local mass/carry Lyapunov candidates, not nonlinear, history-dependent, or root-specific ranks.

### A. Realizable long cores and diagonal weights

All tests below are actual even canonical words: choose a finite half H starting with a positive coefficient, and use q=H++reverse(H). Realize each mirrored pair x by high digit min(9,x) and low digit x-min(9,x); the leading digit is positive. No odd center or artificial external carry is supplied. A guard q_0=1 forces F; q_0=10 forces G. Arbitrarily many repetitions of an interior periodic word and its reflection change only O(1) interface columns in the counts per repetition. Here O(1) is uniform in the repetition length: at any nonneutral coefficient (q !=9) the outgoing bit is determined by q, and hence the next incoming bit is fixed. In a constant 9 run it is fixed by the immediately preceding nonneutral guard.

First w(k,0,0)<=0 for k=0..9: take arbitrarily many constant k cells behind guard 1 in an all-low word, divide W<=0 by the number of core cells, let it increase. For a homogeneous core of k!=9, the true F image in its interior is homogeneous of T(k)=2k for k<=8 and T(k)=2(k-9) for k>=10. Each is even, so no neutral carry ambiguity. Monotonicity and the same long-core limit imply w(T(k),s(T(k)),s(T(k)))>=w(k,s(k),s(k)), s(k)=1 iff k>=10. Every k=10..17 reaches a coefficient <=8 under repeated T: 10->2; 11->4; 12->6; 13->8; 14->10; 15->12; 16->14; 17->16. Thus those diagonal weights are <=0.

For q=9 with carry 1, use H=[1,10]++9^N++[10]. Both directions carry 1 through the 9 core, so F turns it into 0 in the interior. This proves w(9,1,1)<=w(0,0,0)<=0.

For the remaining diagonal 18 use the exact genuine G transition of n=10^L-1:
    q=18^L -> q'=9 18^(L-1) 9.
The initial row has a single start triple (18,0,1) and L-1 diagonal 18 triples; the new row has (9,0,0), the same start triple, L-2 diagonal 18 triples, and (9,1,1). Thus
    w(18,1,1)<=w(9,0,0)+w(9,1,1)<=0.
This proves every diagonal weight nonpositive.

### B. Every matched start/reset pair is nonpositive

For nonneutral a,b define s(a)=[a>=10] and
    M(a,b)=w(a,s(b),s(a))+w(b,s(a),s(b)).
The true long alternating core with outer guard 1 has next alternating interior
    F_2(a,b)=(2(a-10s(a)+s(b)), 2(b-10s(b)+s(a))).
Both output symbols are even, in 0..18. The duplicated center cell, the two outer guards and the immediately adjoining cells cost only O(1) columns independent of core length; both sides of the mirrored finite word contribute the same M per period. Consequently global monotonicity gives M(F_2(a,b))>=M(a,b). This is an inequality between universal weights inferred from actual physical F transitions; it does NOT claim any one finite word has an arbitrarily prescribed F calendar.

For even a=2x,b=2y, x,y in 0..9, pack D=10x+y. The same map gives
    D'=2D-99[x>=5].
For D=0..98 this is doubling modulo 99; D=99 is fixed. The exact disjoint residue cycles have representatives/lengths/a low-digit witness:
    0 / 1 / 0
    1 / 30 / 1
    3 / 10 / 3
    5 / 30 / 10
    9 / 10 / none
    11 / 6 / 11
    15 / 10 / 30
    33 / 2 / 33.
The lengths sum to 99 and the cycles are obtained by repeated doubling modulo 99. The sole nonzero cycle avoiding x,y<=4 is the cycle of 9, namely 9,18,36,72,45,90,81,63,27,54. It consists exactly of the nonzero multiples of 9, i.e. x+y=9. Every other cycle hits an all-low pair and hence has M<=0. D=99 has M<=0 by A.

For that exceptional cycle a+b=18, and (since a,b even) one is high and the other low. Construct the same long core with actual growth guard 10 instead of 1. The true G interior combines one low-side digit with the previous high-side digit. Each is either a-10 or b+1, so every such q'_i=(a-10)+(b+1)=9 (swap a,b if necessary). Any arbitrarily long internal 9 run has diagonal carry triples only; both their weights are <=0 by A. All interface terms are bounded independently of the core length. Therefore monotonicity under these genuine G transitions forces M(a,b)<=0 on the exceptional cycle too.

Now take any h=10..18 and k=0..8. Their alternating core maps by F_2 to an even pair, so M(h,k)<=0 by the preceding classification. In particular
    w(h,0,1)+w(k,1,0)<=0
for every possible start and reset coefficient. This is the crucial nontrivial switch-interface bound.

### C. Actual finite row and true growth

In any row the binary carry word starts at 0. Pair each 0->1 transition with its next 1->0 transition. Each pair has nonpositive combined weight by B, and every diagonal term is nonpositive by A. For F, all switches are paired because c_L=0, so W(n)<=0.

For G there can be one unmatched start. However every real orbit has a flat source within at most three further additions from a growing source: actual G requires q_0>=9, and its new outer coefficient is 1+(q_0 mod 10). Starting at 10..17 gives <=8, starting at 9 gives 10 then 1, starting at 18 gives 9 then (if still G) 10 then 1. Outer coefficient <=8 forces F. By monotonicity W at the original growing source is at most W at that real flat source, already <=0. This proves the theorem globally for actual widths and centers.

### D. Two simpler corollaries

For W=alpha*S+beta*C+gamma*L, with S digit mass and C exact outgoing carry count, the same long flat-core limit for k=2->4 and k=16->14 forces alpha>=0 and alpha<=0. Then k=6->12 and k=12->6 forces beta>=0 and beta<=0. Global monotonicity on growth forces gamma>=0, while separation of all-low forces gamma<=0. Thus the only globally monotone affine separator is identically zero.

A universally nonnegative affine strict rank R=a*S+b*L+c*C+d evaluated only at zero-carry return sources also fails. Consecutive zero-carry sources 1->2 at the same width force a<0. Nonnegativity on arbitrary-width zero-carry all-9 paired words (S=4.5L, C=0) forces b>=-4.5a>0. But the real orbit 16->77->154->605->1111 has consecutive zero-carry sources 16 (S=7,L=2) and 1111 (S=4,L=4), with no intervening zero-carry source. The proposed rank increases by -3a+2b>0. Neither argument excludes a rank depending on intervening positional carry history or restricted to a particular orbit.

## 3. Diagnostic and limits

Exact Python diagnostics passed 1033 physical finite cases, including all nonneutral two-symbol pairs at three repetition lengths, complement G cases, all-9 digits growth, and carried-9 annihilation. Verified modulo-99 cycle partition:
[(0,1,0),(1,30,1),(3,10,3),(5,30,10),(9,10,None),(11,6,11),(15,10,30),(33,2,33)].
The paper proof uses unbounded realizable long cores, not a finite horizon inference. A direct reproduction of the finite cycle check is:
```python
seen=set(); table=[]
for d in range(99):
    if d in seen: continue
    cyc=[]; x=d
    while x not in cyc:
        cyc.append(x); seen.add(x); x=2*x%99
    low=[y for y in cyc if y//10<=4 and y%10<=4]
    table.append((d,len(cyc),low[0] if low else None))
assert table==[(0,1,0),(1,30,1),(3,10,3),(5,30,10),(9,10,None),
               (11,6,11),(15,10,30),(33,2,33)]
assert len(seen)==99
```

A conservative local transfer-potential LP on one-site and adjacent-pair q weights was also tried; no feasible positive tested root was obtained. Those infeasibilities are not a complete no-go for adjacent-pair potentials. A nondeterministic fixed-prefix scout likewise did not supply an all-time closed set; capped searches do not prove impossibility.

No Lean executable was available in this environment, so no kernel verification or standard-axiom audit is asserted for this checkpoint. No original definition modified. Novelty relative to all previous work is unverified. The next genuinely distinct target is an ordered nonadditive or history-dependent return rank using the simultaneous cut equations in section 1, not any sum of fixed local weights on q and both carry bits. We still lack an explicit finite root with finitely many Bad clocks, and thus the requested existence remains unresolved.
