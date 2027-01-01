# Forced rigid phases and complete period-six regenerator audit

2026-12-31. Companion to [the finite physical regeneration and inverse-rigidity checkpoint](README.md), original decimal arithmetic. **Not an existence proof.** No new Lean verification claimed.

## 1. Actual outer clocks force a rigid inverse edge at least once per eight steps

For an even-low p3 profile, write j for the position of 9 and x=q[j+1]-9 in the ten signed odd representatives +/-1,3,5,7,9. The exact maps are F:(j,x)->(j,2x-11*sign(x)) and G:(j,x)->(j-1,10*sign(x)-x). Thus for m=abs(x),

    m      1  3  5  7  9
    F(m)   9  5  1  3  7
    G(m)   9  7  5  3  1

The inverse graph is rigid for F destination magnitude 9, and G destination magnitude 7 or 9, by the full transducer calculation in README. The nonrigid edges are

    9 -F-> 7
    9 -G-> 1
    7 -F/G-> 3
    3 -F-> 5
    5 -G-> 5
    5 -F-> 1.

Every edge out of magnitude 1 is rigid. The only nonrigid directed cycle is the G self-loop at magnitude 5. The original [nonoverflow_growth_bound](../../../lean/P196/Foundations/LychrelDigitSums.lean) states T <= 2*#F+3 for every admissible start and duration T. Applying it at every actual restart rules out GGGG. Therefore a nonrigid walk has at most three initial edges to magnitude 5, three G self-loops there, and one last edge to magnitude 1. Every eight consecutive actual steps of an even-low p3 reference phase evolution contain a rigid inverse edge.

At such an edge, a matching output strip of N ordinary columns requires at least N-b consecutive predecessor columns of the unique reference phase, where b<=8 on F and b<=3 on G. The source cycle is the unique even-low inverse, since both maps permute the even-low p3 profiles. If the output strip includes a G terminal extra, discard it before applying the bound. Thus maximum matching-interval length can increase by at most b+1 at that rigid edge. This constrains joint front regeneration regardless of independent collar widths, but gives no lower bound on forward core survival.

## 2. Complete length-six precursor universe

The genuine K regeneration suggested trying a larger all-calendar-safe p6 reservoir, which can release p3 on one clock and persist safely on others. I enumerated EVERY length-six periodic profile with primitive period six that maps in one cyclic F or G to a member of the 30 even-low p3 profiles. This is an exact finite inverse-transducer enumeration, not a sample of randomly chosen bodies.

For each target p and clock g, enumerate all length-six closed paths in the full inverse graph beginning at phase 0. The q-label word of each closed path is a cyclic precursor; conversely all cyclic precursors give such paths. Check the output with the cyclic carry implementation and discard words of period three. Since the output has primitive period three, any proper period of a six-periodic input must be three (period one or two cannot produce period three). Deduplicate exact words and quotient by rotation.

Results:
* 3,948 distinct primitive six-periodic words; 658 rotation classes.
* All these precursor paths are G paths. No primitive period-six one-clock F precursor in this target family.
* Forward cyclic F/G reachable universe, stopping expansion at body-unsafe vertices: 41,813 rotation classes; 936 initially unsafe vertices.
* Removing the full reverse reachability of the unsafe vertices leaves 18 classes in the entire reachable universe, and **zero of the 658 primitive-six regenerator classes**.

Here unsafe means the periodic profile itself cannot certify standalone palindrome avoidance: all entries <=9, or all entries in {0,11}. As always, this is an arbitrary-calendar cyclic body result; it does not say that each failing calendar is realizable by a genuine finite seed or that the whole orbit is unsafe when its body is. The result rules out the proposed one-clock p6 regenerator as an all-calendar robust stock, not constrained real calendars or larger/nonperiodic precursors.

## 3. Reproduction

Use P, cyc, inverse_graph from the executable section of README.md (Python 3, networkx). Run this addition:

```python
from collections import deque, Counter

E = [p for p in P if min(p)%2==0]
S=set(); counts=Counter()
for p in E:
    for g in (0,1):
        D=inverse_graph(p,g)
        for s in [s for s in D if s[0]==0]:
            def dfs(v,qs):
                if len(qs)==6:
                    if v==s:
                        w=tuple(qs)
                        assert cyc(w,g)==p*2
                        if w[:3]!=w[3:]:
                            S.add(w); counts[g]+=1
                    return
                for _,v2,d in D.out_edges(v,data=True):
                    dfs(v2,qs+[d['q']])
            dfs(s,[])
assert len(S)==3948 and counts==Counter({1:3948})
def canon(w):
    return min(w[i:]+w[:i] for i in range(len(w)))
S={canon(w) for w in S}
assert len(S)==658
seen=set(S); Q=deque(S); R={}; bad=set()
while Q:
    w=Q.popleft()
    if max(w)<=9 or set(w)<={0,11}:
        bad.add(w); continue
    for g in (0,1):
        v=canon(cyc(w,g))
        R.setdefault(v,[]).append(w)
        if v not in seen:
            seen.add(v); Q.append(v)
assert len(seen)==41813 and len(bad)==936
Q=deque(bad)
while Q:
    w=Q.popleft()
    for v in R.get(w,[]):
        if v not in bad:
            bad.add(v); Q.append(v)
assert len(seen-bad)==18 and not (S-bad)
print('primitive p6 precursors:',len(S),'robust:',len(S-bad))
```

## 4. Decision

The physically realized K relay is a new regeneration mechanism, but the whole precursor pool of primitive p6 one-clock regenerators does not support a calendar-independent replenishing reservoir. Rigid inverse phases are forced frequently by the actual outer growth bound. A constructive next lane must bind precursor creation and release to the true head-derived calendar and exact center, or use a larger/nonperiodic stock. Neither the finite K relay nor the inverse upper bound on new core length proves an all-time lower bound on surviving core length.

Lean 4.19 unavailable locally. These are a mathematical consequence of the existing kernel-checked outer bound and new exact Python finite graph computations, with no new claimed kernel check. No altered definition, axiom, sorry, admit, native_decide or branch.
