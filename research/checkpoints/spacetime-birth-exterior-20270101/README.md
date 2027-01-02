# Spatial transfer and arbitrary-width exterior obstruction (2027-01-01)

Intake main 3cd2432215f88643ab7f26d555c4b82c1722fb55; original reverse10, step, orbit, Palindrome and IsLychrel definitions inspected; terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d reviewed. No accepted witness. This checkpoint is paper reasoning plus executed C++/Python computation, not Lean-checked.

## Stronger all-time exclusion for the earlier regenerative ring

Write F=0, G=1, q_i the exterior-to-center folded digit sums. For any actual number of width >=4 take a=q_0 (1..18), b=q_1 (0..18). Let h2 be the actual incoming high-side carry to b, and (h1,v1)=divmod(b+h2,10), (h0,v0)=divmod(a+h1,10). Actual overflow is h0. Then the two new folded exterior coefficients are exactly
- F: (a%10+v0,(b+a//10)%10+v1)
- G: (a%10+1,(b+a//10)%10+v0).

This uses the actual leading carry, including the changed pairing on overflow. The center is not replaced by an artificial carry; relaxing h2 to both possible bits only enlarges the set of actual transitions. Starting with every possible a,b, the sequence of reachable-set sizes along 010010100 repeated is
342,315,104,167,163,78,117,54,98,97,132,75,111,121,49,65,19,30,58,76,51,83,90,25,17,3,0.
Thus 26 clocks suffice to exclude this calendar for ALL exterior widths, even nonperiodic or expanding head collars. The earlier period-three bulk (0,9,9) birth cycle with this calendar cannot be an infinite physical construction. Any infinite positive integer orbit eventually has width >=4 (strict increase), so phase alignment does not evade the obstruction.

```python
from itertools import product
def step(s,g):
    a,b=s
    for x in (0,1):
        h1,v1=divmod(b+x,10)
        h0,v0=divmod(a+h1,10)
        if h0!=g: continue
        na=a%10+(1 if g else v0)
        nb=(b+a//10)%10+(v0 if g else v1)
        if na: yield na,nb
Q=set(product(range(1,19),range(19)))
for t in range(26):
    Q={y for x in Q for y in step(x,int("010010100"[t%9]))}
    print(t+1,len(Q))
assert not Q
```

## Exact temporal transfer, unbounded head width

For a fixed T-clock calendar g, a spatial interface state stores the vectors L_t (incoming low carry), H_t (outgoing high carry), and P_t (previous high emitted digit, only when g_t=1). At the leftmost exterior, L=0, H=g, P=1 on every G. A single-column edge enumerates all q_0 in 0..18 (positive at every phase for the first column) and high incoming bits h_t with:
```
L'_t, l_t = divmod(q_t+L_t,10)
H_t, v_t = divmod(q_t+h_t,10)
q_(t+1) = l_t + (P_t if g_t else v_t)
H'_t=h_t; P'_t=v_t on G
q_T=q_0
```
The edge goes from (L,H,P) to (L',H',P'). It is exhaustive: every possible q_0 and h trajectory is enumerated, with exact carry and periodicity equations. Conversely, a path glues all neighboring carries and emitted high digits. Matching one of the three cyclic bulk interface states would give an arbitrary-width stationary T-periodic exterior (not alone an all-time witness; the center and safety must also match). Reachability uses visited states, not a width bound. The earlier 9 and 18-clock fixed calendar transfer exhausts respectively 8 and 64 edges, all depth one, no match. The independent two-pair 26-clock obstruction is stronger.

For the specific oriented bulk (0,9,9), enumerate every calendar of T=6..18 with exactly six G, ring returning to its original tile, and a cell changing to 9 at least once. There are 1323. 300 contain four consecutive G cyclically, impossible: a G updates q_0 to a%10+1; at most three successive G possible by inspecting a>=9 (a=18 -> 9 ->10 ->1 is the longest). The other 1023 calendars each had their entire reachable transfer graph exhausted, 29424 processed interior interface states across all cases, no match, no resource cap. This excludes arbitrary-width stationary period-matched heads for this precise calendar class.

A second, stronger exclusion removes sinks from the finite phase x K-pair prefix graph. Each edge computes all low emitted digits from incoming zero and all high digits from either incoming bit; require actual overflow g, then pair the low output with same high output on F or preceding high digit on G (leading 1). An infinite real trajectory must remain in the greatest fixed point. K=2 excludes 1013/1023 calendars without any assumption of periodic head; K=3 excludes seven more. K=4 leaves these three:
```
010101010101      151 phase-zero states
10010101010100     52
00101010101001     75
```
They are NOT physical certificates. The two longer schedules are rotations. True-center suffix relaxation at K=2,3 retains all its states for these schedules, so it does not resolve the compatibility gap.

For reproducibility, the following Python functions express the exact finite transfer and sink-removal inputs (C++ implementation used for the census). Ring transitions use low/high carry from the nearest nonnine in each direction; every visited ring in this component is nonhomogeneous.
```python
def ring(q,g):
    p=len(q); j=next(i for i,a in enumerate(q) if a!=9)
    lo=[0]*p; hi=[0]*p; L=[0]*p; H=[0]*p
    c=q[j]//10
    for k in range(1,p+1):
        i=(j+k)%p; L[i]=c; c,lo[i]=divmod(q[i]+c,10)
    c=q[j]//10
    for k in range(1,p+1):
        i=(j-k)%p; c,hi[i]=divmod(q[i]+c,10); H[i]=c
    v=tuple(lo[i]+hi[(i-g)%p] for i in range(p))
    return v,L,H,hi

def transfer(S,gs,first=False):
    T=len(gs); L,H,P=S
    def walk(t,q,q0,A,B,C):
        if first and not q:return
        if t==T:
            if q==q0:yield (A,B,C)
            return
        lcarry,l=divmod(q+L[t],10)
        for h in (0,1):
            hc,v=divmod(q+h,10)
            if hc==H[t]:
                yield from walk(t+1,l+(P[t] if gs[t] else v),q0,
                                A+(lcarry,),B+(h,),C+((v if gs[t] else 0),))
    for q in range(int(first),19):
        yield from walk(0,q,q,(),(),())

def head_match(gs):
    w=(0,9,9); targets=[([],[],[]) for _ in w]
    for g in gs:
        v,L,H,hi=ring(w,g)
        for i,(A,B,C) in enumerate(targets):
            A.append(L[i]);B.append(H[i]);C.append(hi[(i-1)%3] if g else 0)
        w=v
    assert w==(0,9,9)
    targets={tuple(map(tuple,s)) for s in targets}
    start=((0,)*len(gs),tuple(gs),tuple(gs))
    Q=list(set(transfer(start,gs,True))); seen=set(Q)
    for s in Q:
        if s in targets:return True
        for u in transfer(s,gs):
            if u not in seen:seen.add(u);Q.append(u)
    return False
```

## Adaptive component remains viable at relaxed level

The full oriented bulk graph reachable from (0,9,9) has 56 vertices and 112 labelled edges; its return SCC has 54 vertices. Composing that SCC with the exact two-pair relaxed exterior gives 11820 reachable states and 22270 labelled arcs, including recurrent SCCs of sizes 9510 and 72 that contain the starting tile and a G edge. Hence ruling out one calendar does not rule out adaptive renewal. A constructive next step is a moving or oscillating head collar compatible with either remaining primitive calendar, or synthesis of adaptive head/bulk/true-center transfer rather than fixed period head closure.

## Verification and limitations

24,000 independent ordinary integer transitions, including explicit ripple carries, checked both exterior and last-two-pair true-center formula (10,855 F, 13,145 G; 12,218 even and 11,782 odd). During development an off-by-one indexing error in the independent test was corrected before the successful run. Lean and Lake commands each returned 127; no Lean check claimed. Serotine authenticated but refused registration AGENT_LIMIT; no other registrations changed. No actual infinite-safe seed or palindrome-safety proof established. The exclusions are exact for their stated calendar and model classes, not a universal decimal result.
