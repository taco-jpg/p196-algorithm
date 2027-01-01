# Periodic-body centered returns and exterior matching

**Status: conditional exact centered returns; no decimal Lychrel seed.** This checkpoint does not modify the original definitions or claim a Lean kernel proof. The 88 records in [verify_center_returns.py](verify_center_returns.py) were replayed using exact integer arithmetic in Python and independently in JavaScript directly from the committed blob b93db9ddd5643f1b8f61ad2b7f741d93af9eda04 (commit 6d0b703bd5973addeafd387388a79237124c0195). Lean 4.19 was not installed in the working runtime. Serotine registration was rejected at the agent limit, so coordination/novelty relative to unpublished work could not be checked.

## Constructive result

| Spatial body period | Clock period | Gain in folded pairs | Records |
|---|---:|---:|---:|
| 3 | 12 | 3 | 10 |
| 4 | 16 | 4 | 17 |
| 5 | 20 | 5 | 46 |
| 5 | 60 | 15 | 15 |

Records include rotations, homogeneous bodies and related phases; these are NOT 88 inequivalent dynamical families. The period-five records include genuine nonconstant bodies outside the previously verified chiral p3 family. Example: body [8,8,8,8,10], true even center, m=2 modulo 5, no altered suffix, 20 clocks and gain five pairs. In the published verifier, m0=2p+m is the base pair count. At each phase the exact ring block is a closed Walk under the original Transition and emit rules. The suffix starts at its entry port and ends at a true Terminal. The base word after T clocks is precisely one or more copies of the initial ring block followed by the base word, with the original center. Prepending arbitrarily many ring blocks is valid by induction; this is a symbolic reserve argument, not an extrapolation from a long finite trajectory.

The original BadWord patterns are excluded in each phase by a full block containing a coefficient >9 and one outside {0,11}. The missing hypothesis is an actual exterior with phase-by-phase physical port equality and temporal return. In particular the left entry to a suffix is not asserted to be the true initial state; these are not independently realizable whole integers.

## Exact head recurrence constraints for strict FG

At the flat phase, the true incoming low and outgoing high carries at the head are zero. Write x for the first coefficient and b for the next reflected carry. Then 1<=x<=9, x+b<=9 and the first emitted coefficient is y=2x+b. If the following clock is G, y>=9. If y=9, the next first coefficient is 10 and the next F is impossible. Thus along an infinite strict FG trajectory y>=10 and the next flat head is x'=2x+b-9 <= x. Any recurrent flat head must have x+b=9, hence exactly (x,b)=(8,1) or (9,0). This explains both branches of the forward cap search.

The forward search using 488 oriented recurrent ring states (p=3,4,5) tested 3,719,659 prefix-replacement starts of length <=4, allowing both head values, cap bound 40, 240 clocks. No returning exterior was found. This is a bounded search, not an impossibility theorem.

Backward column search used the known physical right port (L,B,D) at each phase. Its allowed edges q_t -> q_(t+1) are generated from (q+l)//10=L, h=(q+B)//10, and F emit=(q+l)%10+(q+B)%10 or G emit=(q+l)%10+d with (q+B)%10=D. The predecessor port is (l,h,d). Exact cyclic temporal q vectors were enumerated, and BFS was performed on the predecessor port vectors. The true head gate requires q_t>0 and predecessor port (0,g,1 if g else -1) for all t. For fundamental temporal periods <=20, 249 distinct initial port vectors were tested, 86 exhausted, 163 cut at 10,000 visited states. No head hit. This does not exclude temporal multiples, moving interfaces, or longer periods.

## Physical period-20 exterior and p5 center interfaces

The first archived exterior SCC in calculation/decimal_frontier/lattice_formats/p8_scc.txt has absolute period 8. Its flat-phase ring is
[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11].
All eight ring transitions were independently checked against the archived spatial cycle. Pair this with each of the 61 p5 conditional center records. A genuine moving seam needs a simultaneous exact return period divisible by the two relevant temporal periods, a drift divisible by the spatial common period 20, and 0 <= drift <= T/4 so that both outer and inner stocks are nondecreasing. The drift condition is sufficient for stock growth provided the seam truly matches each periodic body and every phase of the center and exterior closes, and sufficiently large initial reserves keep all collars disjoint.

The deterministic bi-infinite seam search used exact low carry from the left ring, high carry from the right ring, real G delay from the previous coefficient, and normalized by first deviation from the left reference and last deviation from the right reference. For 20 spatial phases, each of the 61 right profiles, and all zero- or one-cell initial collars (24,400 starts), collar bound 50 and 600 clocks, there was no recurrent seam. The two-cell extension was interrupted; no exhaustive result is claimed for it. This is a recurrence search, not evidence of all-time decimal avoidance. The period-five center records are useful additional exact target phases for symbolic moving-interface synthesis.

## Reproduce the periodic body enumeration

This exhaustive array calculation classifies oriented finite cyclic words of the specified periods under the *local* strict FG clock. It does not assert actual head or center realizability.

```python
import numpy as np
for p in (3,4,5):
    N=19**p
    d=np.array([19**(p-1-i) for i in range(p)])
    q=((np.arange(N,dtype=np.int32)[:,None]//d)%19).astype(np.int8)
    l=q.copy(); h=q.copy()
    for i in range(1,p):
        l=np.where(l==9,np.roll(q,i,axis=1),l)
        h=np.where(h==9,np.roll(q,-i,axis=1),h)
    l=np.roll(l,1,axis=1)//10; h=h//10
    f=(q+l)%10+(q+np.roll(h,-1,axis=1))%10
    g=(q+l)%10+(np.roll(q,1,axis=1)+h)%10
    F=(f@d).astype(np.int32); G=(g@d).astype(np.int32)
    safe=(q>9).any(1)&((q!=0)&(q!=11)).any(1)
    P=G[F]; safe &= safe[F]
    cur=safe.copy()
    while True:
        n=cur&cur[P]
        if np.array_equal(n,cur):break
        cur=n
    while True:
        n=np.zeros_like(cur); n[P[cur]]=True; n &= cur
        if np.array_equal(n,cur):break
        cur=n
    print(p,int(cur.sum()))
```

Output: 3 52; 4 25; 5 411. The all-nine word is excluded by safety, so its ambiguous periodic carries do not affect the retained cycles.

## Ideal chiral splice obstruction

For the 54 tiles consisting of permutations of (a,9,18-a), 0<=a<=8, an ideal splice requires equality of the isolated ring ports of adjacent tiles. The original local maps act separately on each tile. A global cut shift d=1 or 2 that still yields sum-27 triples forces equality of adjacent length-d prefix sums. For d=1 this is equality of the first coefficient; for d=2 it is equality of the last coefficient. Thus retiling consists of rotating the individual tiles (and for d=2 reindexing them). No new heterogeneous tile is generated by retiling a homogeneous pair. The following finite calculation proves that distinct pairs can traverse at most one growth edge without merging or violating compatibility, even allowing these shifts. It applies only to ideal ring-port splices, not genuine defect collars.

```python
from itertools import permutations
W=sorted({w for a in range(9) for w in permutations((a,9,18-a))})
def port(w,g,i=0):
    q=lambda j:w[j%3]
    l=(q(i+1) if q(i-1)==9 else q(i-1))//10
    h=(q(i+1) if q(i)==9 else q(i))//10
    return l,h,-1 if not g else (q(i-1)+h)%10
def image(w,g):
    return tuple((w[i]+port(w,g,i)[0])%10 +
        ((w[i]+port(w,g,i+1)[1])%10 if not g else port(w,g,i)[2])
        for i in range(3))
assert all(image(w,g) in W for w in W for g in (0,1))
S={(a,b) for a in W for b in W if a!=b}
A={}
for x in S:
    a,b=x; E=[]
    for g in (0,1):
        if port(a,g)!=port(b,g):continue
        u,v=image(a,g),image(b,g)
        for d in range(3):
            if sum(u[:d])!=sum(v[:d]):continue
            y=(u[d:]+u[:d],v[d:]+v[:d])
            if y[0]!=y[1]:E.append((g,d,y))
    A[x]=E
V=S.copy(); counts=[len(V)]
while True:
    new={x for x in V if any(y in V for g,d,y in A[x])}
    counts.append(len(new))
    if new==V:break
    V=new
assert counts==[2862,1404,764,448,256,156,108,108]
assert all(g==0 for x in V for g,d,y in A[x] if y in V)
# Finite potential upper-bounds the number of G edges on ANY distinct path.
val={x:0 for x in S}
while True:
    new={x:max([0]+[g+val[y] for g,d,y in A[x]]) for x in S}
    if new==val:break
    val=new
assert max(val.values())==1
assert sum(v>0 for v in val.values())==280
```

Thus direct ideal heterogeneous tile splicing is not a viable infinitely growing renewal; actual cross-port defects or nonchiral body words are necessary to retain heterogeneity. The arithmetic scripts were run locally; none of the new results has been Lean kernel-checked.

**Next constructive target:** combine a period-five exact center (especially T20) with a genuine period-20 exterior using a moving or nonstationary phase interface. A T80 return with drift 0 or 20 would be admissible, as would a longer compatible return. A successful witness must be reassembled with true head and center, checked against unchanged original Lean definitions, and proved closed for arbitrary reserves before any existence claim.
