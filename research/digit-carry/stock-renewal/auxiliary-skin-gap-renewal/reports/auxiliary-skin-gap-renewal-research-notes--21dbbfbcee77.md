# Auxiliary-skin gap renewal: rank capacity and arbitrary-block contact births (2027-01-01)

Status: PAPER PROOF + literal integer controls, Lean NOT RUN, decimal Lychrel existence OPEN. Distinct from the fixed P53 auxiliary contact and its eleven-clock genealogy. No scheduled task, native slot, workflow, or branch change. All steps use original whole-number decimal reversal.

## 1. Rank capacity of separated charts

Let n have true width H, LSD-first symmetric raw digit sums q_i=d_i+d_(H-1-i). Let k be the minimal exterior support width, so the central raw zero run has length z=H-2k>0. A separated skin n=A*10^(2p)+L with w=digits(A)=H-2p, 0<=L<10^w and w<2p requires w>=k. Hence p<=P=floor((H-k)/2).

Write c_i for the actual ordinary addition carry, c_0=0, d'_i=q_i+c_i-10c_(i+1), c_(i+1)=floor((q_i+c_i)/10); the extra leading digit is c_H. On a central raw-zero interval the carry becomes zero after at most one column. At G, the target outer-pair position k has the digit d'_k and the digit d'_(H-k). If q_(k-1)>=10, d'_k=1; otherwise the reflected nonzero old edge digit d'_(H-k)=q_(k-1)>0. All more interior positions are zero, unless the center is reached. Thus, whenever the positive gap survives, G gives H'=H+1, k'=k+1, z'=z-1. At F, q_(k-1) nonzero implies either its reflected normalized digit is nonzero or the low carry creates a 1 at k. The support cannot retreat and can advance at most one: H'=H, k' in {k,k+1}, z'=z or z-2. These are true-width assertions, not padded-center dynamics.

Therefore P never increases in a positive-gap episode. An infinite positive-gap episode is impossible, since the strictly increasing positive ordinary orbit must grow in width infinitely often. Same-width same-next splitting does not change the raw word (and thus does not change k). For completeness, equality of the raw polynomial at two equal widths forces equality of raw words: at the first outer differing pair, the difference is divisible by 10 by the units congruence after removing equal outer pairs. Its magnitude is at least 10, and its high contribution dominates every lower difference, bounded by 18 per digit. Contradiction. For unequal-width same-next aliases, apply the same capacity identity to the common target Y: any separated predecessor of a separated Y has H in {H_Y-1,H_Y}, k in {k_Y-1,k_Y}, and 0<=P(parent)-P(Y)<=1. Thus variable physical calendar and different-width aliases cannot accumulate an artificial rank gain inside a separated episode. No bound across actual center contacts is asserted.

## 2. Exact necessary fresh-gap birth condition

If a true target has central zero gap z>=3, its ordinary zero digits occupy I=[k,H'-1-k]. Each zero digit permits only (carry in,carry out,raw)=(0,0,0),(0,1,10),(1,1,9). A run of zero digits therefore has raw form 0^a (optional single 10) 9^b. At F the interval is symmetric in the source, so it must be uniformly 0 or uniformly 9: a single 10 would be at the center and symmetry contradicts unequal 0/9 sides (z>1). At G the reflected source interval overlaps I in z-1>=2 columns. This symmetric overlap must again be uniformly 0 or 9. Its last extra column cannot be 10: the reflected preceding column would also be 10 and force carry 1 entering I, contradicting the required preceding zero-raw run. The first extra column is its mirror. Thus the source has a symmetric central run of length z+1, all 0 or all 9. A fresh long gap without a preceding positive gap must come from a uniform raw-nine run with incoming carry 1; source width must be even since a true odd center raw coefficient is even. This gives a necessary regeneration event rather than a finite horizon.

## 3. Arbitrarily large actual contact births, independent blocks and two different Phi classes

Choose even h>=4, Q=10^h. Pick independent digits e_0,...,e_(h/2-1), and set e_(h-1-i)=9-e_i. Write E=sum e_i 10^i, V=R_h(E), so E+V=Q-1. Take e_0>=1 and the full raw symmetric source with outer-to-center half-row
   (9+e_0,...,9+e_(h-1), 9^(h/2)).
Its true width is 3h. Realize each mirrored pair by a digit split with leading positive (outer raw >=10); the central raw-nine pairs certify nonpalindromicity. At the true first G, carry 1 persists through every exterior raw coefficient and the center-nine stock. Normalized low cap is E-1, central digits zero, and the high cap is Q+V. Thus
   X=(Q+V)Q^2+E-1
has true width 3h+1. This is an actual auxiliary skin with A+L=2(Q-1), so D0=1 in the coordinate A(Q^2-1)+(D+1)(Q-1). The second true step uses R_(h+1)(E-1)=10V-Q, R_(h+1)(Q+V)=10E+1, and has exact value
   Y=11(VQ^2+E).
Its cap sum is 11(Q-1), so D1=10. The standard disjoint scalar Phi(D)=D+10^digits(D)-rev(D) gives Phi(1)=10 and Phi(10)=109: distinct skew classes. This arithmetic coordinate statement does NOT identify the physical auxiliary orbit with the disjoint scalar dynamics.

GF family: e_0=3, e_1 in {7,8}, all other independent digits in 1..8. Then .37Q<=V<.39Q, 4Q<11V<5Q, and the second clock is F. X ends 2 and starts 1; Y ends 3 and starts 4. GG family: e_0=9, e_1 in 1..8, all other independent digits in 1..8. Then .91Q<=V<Q, 11V>10Q and the second clock is G; X ends 8 and starts 1, Y ends 9 and starts 1. All source and target values are nonpalindromic. Leading widths are respectively 3h,3h+1,3h+1 or 3h+2. The cap products are separated since h>=4 (actual high cap width <=h+2<2h); low cap also fits. The construction permits arbitrarily many independent mirrored complementary blocks, and genuinely different calendars, not a fixed P53 word.

## 4. Exact unequal-calendar preimages into the SAME actual X and Y

For a flat even-source predecessor, the inward carry state is (a,b)=(low incoming, high outgoing) and its successor is (x,y)=(low outgoing, high incoming). For each source raw pair q, the necessary and sufficient local equations are x=floor((q+a)/10), b=floor((q+y)/10), and target raw pair r=(q+a)%10+(q+y)%10. Start state 00, true even terminal x=y.

For r even in {10,12,14,16}, the state map is 00->00, 01->10, 10->01, 11->11. For odd r in {11,13,15,17}, the map is 00->01->11->10->00. For r=18 the edge 00->00 exists (q=9); this is the only possible 18 in our restricted exterior and occurs at the initial GG column. For r=9 the same four-cycle is available, with additional loops on 01 and 10. These follow by substitution in the displayed local equations. The central 9 stock has h/2>=2 columns. From any exterior final state, traverse the cycle and, if parity adjustment is needed, use one off-diagonal loop to end on 00 or 11. Thus exact true-center F preimages exist for the entire restricted arbitrary E family. Split their outer positive q<=9 with leading q and units 0, so the predecessor is nonpalindromic. The actual F result shares the target raw q word and has exactly the SAME next X, followed by Y. Therefore GF/FGF and GG/FGG are genuine unequal-clock common futures, with every intermediate clock safe.

A separate free-word contact birth: for any concatenation W of symbols 9 and blocks (14,14,4,4), take half-row (6,W,14) and realize it with unequal outer digits. The flat inverse states start 00, q=6 takes state 01, every 9 loops and every (14,14,4,4) returns to 01; final q14 goes to 11 (true even center). F gives half-row (13,9^(|W|+1)), and actual G gives 14*10^(H-1)+3 with H the initial even width. Both steps safe (initial split unequal, F output begins 7 ends 6, final begins 1 ends 3). This demonstrates actual center-gap birth from arbitrarily nonuniform blocks, not merely rank bookkeeping.

## 5. Verification and missing global step

Executed Python integer controls: 936 each GF and GG arbitrary complementary-block births, 936 each FGF and FGG unequal-calendar coalescences; 500 nonuniform FG center births; 7657 positive-gap physical support transitions; 1697 fresh long-gap birth controls. All PASS. The general statements above are paper arguments, not extrapolated from a finite orbit horizon. Local environment has no Lean executable; no Lean declaration, kernel verification, standard-axiom audit or native job is claimed.

The precise remaining obstacle: the new X,Y chart changes Phi class but keeps rank h. h is unbounded across the family, NOT along a single orbit. The prior interval rank-ceiling proof excludes indefinite renewal with no physical center contact. Neither an exact strict rank jump for this new family, nor a return from Y through actual contact to another centered raw-nine source at larger rank, has been constructed. The direct and one-extra-clock representatives have a common future but do not let us choose a different deterministic future. No finite positive Lychrel seed or all-time invariant has been established.

## 6. Reproduction (core family and full carry selector)

```python
from random import Random
rng=Random(9641154)
def R(n,w=None):
    t=str(n)
    return int((t if w is None else t.zfill(w))[::-1])
def F(n): return n+R(n)
def raw(n):
    d=list(map(int,str(n)[::-1]))
    return [x+y for x,y in zip(d,d[::-1])]
def make(q,outer=None):
    hi=[max(0,x-9) for x in q]
    if outer is not None: hi[0]=outer
    lo=[x-y for x,y in zip(q,hi)]
    return int(''.join(map(str,hi+lo[::-1])))
def flat_preimage(target):
    paths={(0,0):[]}
    for r in target:
        new={}
        for (a,b),path in paths.items():
            for q in range(19):
                for y in range(2):
                    x=(q+a)//10
                    if (q+y)//10==b and (q+a)%10+(q+y)%10==r:
                        new.setdefault((x,y),path+[q])
        paths=new
    q=next(paths[s] for s in [(0,0),(1,1)] if s in paths)
    n=make(q,q[0])
    assert len(str(F(n)))==len(str(n)) and raw(F(n))==target+target[::-1]
    return n
counts={}
for h in range(4,82,2):
    Q=10**h
    for mode in ['GF','GG']:
        for _ in range(24):
            lo=[rng.randrange(1,9) for _ in range(h//2)]
            lo[0]=3 if mode=='GF' else 9
            lo[1]=rng.randrange(7,9) if mode=='GF' else rng.randrange(1,9)
            e=lo+[9-d for d in lo[::-1]]
            E=sum(d*10**i for i,d in enumerate(e)); V=R(E,h)
            q=[9+d for d in e]+[9]*(h//2)
            n=make(q); pre=flat_preimage(q)
            X=(Q+V)*Q**2+E-1; Y=11*(V*Q**2+E)
            assert F(n)==X and F(X)==Y and F(F(pre))==X
            assert len(str(n))==3*h and len(str(X))==3*h+1
            assert len(str(Y))==3*h+1+(mode=='GG')
            assert all(t!=R(t) for t in [n,pre,F(pre),X,Y])
            counts[mode]=counts.get(mode,0)+1
print(counts)
```
