# Finite p6-to-p3 regeneration, inverse rigidity, and centered-stock audit

2026-12-31. Original decimal reverse-and-add; protected-core lane. **Partial result only.** No finite all-time invariant or decimal Lychrel witness has been established. Exact arithmetic proof below; independent Python finite graph computation, not a new Lean kernel check.

## 1. An actual finite regeneration with a true center

Use the original folded raw pair coefficients and terminal convention from
[Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean)
and the original BadWord/realization theorems in
[LychrelDigitSums.lean](../../../lean/P196/Foundations/LychrelDigitSums.lean).

For m >= 1 and 0 <= r <= 4, put

    K = (9,14,18,0,4,9)
    W = K^m, odd center c = 10+2r.

The source is physically admissible: all pair coefficients are in 0..18, leading coefficient 9 > 0, and the actual odd center is even. In particular it can be realized by choosing low digit max(0,q-9), high digit min(9,q) for every mirrored pair, and central digit c/2.

Claim: one **genuine growth** (not an independently chosen clock) gives the even folded row

    [10,4,14] ++ (9,4,14)^(2m-1) ++ [2r].

Proof: the low inlet is 0 and every copy of K has low outlet 0. Its normalized low digits are (9,4,9,1,4,9). The actual central digit normalization has carry (c+0)//10=1 and digit 2r. Thus the high inlet from the true center is 1; every copy of K has high outlet 1, and normalized high digits in the same exterior-to-center index order are (0,5,8,0,5,0). The true outer carry is consequently 1. For G the first low digit adds the actual sentinel 1, giving 10; all subsequent low digits add the previous high digit. The terminal extra adds the normalized center digit 2r to the final high digit 0. There is no odd center in the output. This proves the formula for all m,r, including m=1.

No cyclic length-three window in K belongs to the p3 family (permutations of (a,9,18-a), 0<=a<=8). The finite input therefore has no such triple entirely in its stock, whereas its output contains 2m-1 disjoint genuine p3 tiles, all with high coefficient 14. Both raw rows exclude the original BadWord patterns. This is actual tile creation, not just a translated pre-existing p3 interval.

This is **single-use**, not a recurrence. Interior p3 evolves to p3 under both exact periodic maps, so a pure interior cannot recreate K. Further, K itself is not all-calendar safe: cyclic F,F,G,G,F maps it successively to

    (9,9,17,1,9,9)
    (9,9,14,4,9,9)
    (9,9,4,9,14,9)
    (9,9,14,14,4,4)
    (9,9,9,9,9,9).

These are periodic-body calculations, not a claim that the five clocks occur on the finite K seed. A replenishing defect front must regenerate K or another suitable precursor, and must prove the actual calendar; neither is supplied.

## 2. Exact inverse rigidity: front regeneration is phase-dependent

For a target periodic triple p, use the original ordinary-column transducer. A state is (i,l,h,z), with i mod 3, low and high bits l,h, and z=-1 on F or the actual previous high digit on G. A q-labelled edge chooses v in {0,1}, q in 0..18, with

    u=(q+l)//10, A=(q+l)%10
    h=(q+v)//10, B=(q+v)%10
    A+(B if F else z)=p[i],

and ends at (i+1 mod 3,u,v,-1 if F else B).

Every genuine ordinary-column inverse strip is a path in this graph; no synthetic head or center is used to claim physical existence. A G terminal extra is NOT an ordinary-column edge and must be excluded from such a strip.

For the indicated targets the complete graph has exactly one cyclic SCC, a simple 3-cycle. The following are phase-zero labels on that cycle and the longest path length in the condensation DAG (all inter-SCC edges cost one):

| output triple p | clock | unique recurrent input triple | total transient edge budget |
|---|---|---|---:|
| 9,0,18 | F | 9,10,8 | 8 |
| 9,18,0 | F | 9,8,10 | 8 |
| 9,0,18 | G | 10,9,8 | 3 |
| 9,2,16 | G | 12,9,6 | 3 |
| 9,16,2 | G | 6,9,12 | 3 |
| 9,18,0 | G | 8,9,10 | 3 |

Rotating the phase rotates the input labels and preserves the bounds. In an ordinary output interval of N matching coefficients, a corresponding predecessor interval of length at least N-b (b in the final column) lies on the unique 3-cycle, whenever N>b. Proof: the projection of any directed path to the condensation DAG has at most b edges; all cyclic edges must be consecutive because leaving and re-entering the same SCC would contradict acyclicity. Every internal edge of that unique cycle carries its prescribed p3 label. Hence at these phases macroscopic regeneration is impossible; at most b coefficients can be attributed to the two transient fronts combined. This is a joint bound, not an assumption of independent front speeds. It applies equally to actual nonperiodic collars and arbitrary lengths, as a necessary ancestry constraint.

Other phases are not rigid: e.g. target (9,4,14) on G has both a p3 cycle and the K p6 cycle above. F output (9,2,16) has a branching cyclic SCC of 12 vertices and 14 edges. Therefore a global argument treating all p3 births as mere transport would be invalid.

A useful restricted bulk phase representation: the 30 triples with even a are closed and both maps permute them. Write j for the position of 9 and x=q[j+1]-9 in {-9,-7,-5,-3,-1,1,3,5,7,9}. Then F sends (j,x) to (j,2x-11*sgn(x)); G sends it to (j-1,10*sgn(x)-x). Thus x under F is multiplication by 2 modulo 11 in the unique signed odd representatives. Both maps preserve the even-low family, whose high is always even and >=10 (so never 11). More generally the full 54-family is safe because even when the high is 11, the coefficient 9 excludes the second BadWord pattern.

## 3. Alternate center-compatible periodic stock audit

A truly reflection-symmetric periodic q profile can eliminate center erosion when its actual center aligns with the reflection axis and its fixed-point parity is valid. I checked the restricted proposal of a nonconstant such profile robust under BOTH F/G at every phase, not just a prescribed calendar.

Enumerate period p=2..8 profiles with q[i]=q[(s-i) mod p], s=0 or 1, and even coefficients at reflection fixed points; quotient by rotation. This includes both axis types up to rotation (one type for odd p). The parity restriction is automatically true after a cyclic physical update with reflected phase. Cyclic carry is unique whenever some coefficient differs from 9. Exact F/G preserves reflection with the axis shifted by g; the code checks that every successor of a safe profile remains in the enumerated universe. Mark as unsafe for *standalone body safety* all profiles having no high coefficient, or supported entirely on {0,11}; remove their entire backward reachability under arbitrary F/G. Counts of rotation classes and survivors:

| p | classes | survivors |
|---:|---:|---:|
| 2 | 64 | 1 |
| 3 | 190 | 1 |
| 4 | 1180 | 1 |
| 5 | 3610 | 1 |
| 6 | 21565 | 1 |
| 7 | 68590 | 1 |
| 8 | 409015 | 1 |

The sole survivor in each case is homogeneous 18. This does not exclude prescribed physical calendars, wider bodies, nonperiodic bodies, or a finite orbit that remains safe through its collars when its bulk fails the standalone test. It eliminates the specific all-calendar nonconstant reflection-symmetric replacement with these periods. It does not solve the outer defect front.

## 4. Reproduction (Python 3 + networkx)

Save the following as a Python file and run it. No decimal reverse-and-add definition is replaced. The finite relay is also checked against actual integer reverse-and-add for sample parameters; the displayed carry proof is parameter-uniform. The SCC and centered-stock counts are executable finite computations, not Lean certificates.

```python
from itertools import permutations, product
from collections import deque
import networkx as nx

P = {p for a in range(9) for p in permutations((a,9,18-a))}
E = {p for p in P if min(p)%2 == 0}
K = (9,14,18,0,4,9)

def cyc(p,g):
    n=len(p)
    l=0
    for q in p: l=(q+l)//10
    A=[]
    for q in p:
        A.append((q+l)%10); l=(q+l)//10
    h=0
    for q in p[::-1]: h=(q+h)//10
    B=[]
    for q in p[::-1]:
        B.append((q+h)%10); h=(q+h)//10
    B=B[::-1]
    return tuple(A[i]+B[(i-g)%n] for i in range(n))

assert len(P)==54 and len(E)==30
for g in (0,1):
    assert {cyc(p,g) for p in P} <= P
    assert {cyc(p,g) for p in E} == E
assert all(tuple((K+K)[i:i+3]) not in P for i in range(6))
assert cyc(K,1)==(9,4,14)*2
w=K
for g in (0,0,1,1,0): w=cyc(w,g)
assert w==(9,)*6

def raw(n):
    d=list(map(int,str(n)[::-1]))
    q=[a+b for a,b in zip(d,d[::-1])]
    return q[:len(q)//2], q[len(q)//2] if len(q)%2 else None

def realize(w,c):
    low=[max(0,q-9) for q in w]
    high=[min(9,q) for q in w]
    d=high+([] if c is None else [c//2])+low[::-1]
    return int(''.join(map(str,d)))

for m in (1,2,3,17,50):
    for r in range(5):
        w=list(K)*m; c=10+2*r
        n=realize(w,c)
        assert raw(n)==(w,c)
        z=n+int(str(n)[::-1])
        assert raw(z)==([10,4,14]+[9,4,14]*(2*m-1)+[2*r],None)

def inverse_graph(p,g):
    D=nx.MultiDiGraph()
    for i in range(3):
        for l in range(2):
            for h in range(2):
                for z in (range(10) if g else [-1]):
                    s=(i,l,h,z); D.add_node(s)
                    for q in range(19):
                        u,A=divmod(q+l,10)
                        for v in range(2):
                            hh,B=divmod(q+v,10)
                            if hh==h and A+(z if g else B)==p[i]:
                                t=((i+1)%3,u,v,B if g else -1)
                                D.add_edge(s,t,q=q)
    return D

table=[
 ((9,0,18),0,(9,10,8),8),
 ((9,18,0),0,(9,8,10),8),
 ((9,0,18),1,(10,9,8),3),
 ((9,2,16),1,(12,9,6),3),
 ((9,16,2),1,(6,9,12),3),
 ((9,18,0),1,(8,9,10),3)]
for p,g,labels,b in table:
    D=inverse_graph(p,g)
    C=[c for c in nx.strongly_connected_components(D)
       if len(c)>1 or any(D.has_edge(x,x) for x in c)]
    assert len(C)==1 and len(C[0])==3
    e=[(x,y,d['q']) for x,y,d in D.edges(data=True)
       if x in C[0] and y in C[0]]
    assert len(e)==3
    assert tuple(q for x,y,q in sorted(e))==labels
    assert nx.dag_longest_path_length(nx.condensation(D))==b
    print(p,g,labels,b)

D=inverse_graph((9,2,16),0)
assert any(len(c)==12 and
           sum(x in c and y in c for x,y in D.edges())==14
           for c in nx.strongly_connected_components(D))

def symmetric_audit(p):
    def canon(w): return min(w[i:]+w[:i] for i in range(p))
    def generate(s):
        orb=[]; seen=set()
        for i in range(p):
            if i in seen: continue
            o={i,(s-i)%p}; seen |= o; orb.append(o)
        for a in product(*[range(0,19,2) if len(o)==1 else range(19)
                           for o in orb]):
            w=[0]*p
            for x,o in zip(a,orb):
                for i in o: w[i]=x
            yield canon(tuple(w))
    S=set(generate(0))|set(generate(1))
    rev={w:[] for w in S}; bad=set()
    for w in S:
        if max(w)<=9 or set(w)<={0,11}:
            bad.add(w); continue
        for g in (0,1):
            v=canon(cyc(w,g))
            assert v in S
            rev[v].append(w)
    Q=deque(bad)
    while Q:
        w=Q.popleft()
        for v in rev[w]:
            if v not in bad: bad.add(v); Q.append(v)
    assert S-bad=={(18,)*p}
    return len(S)

for p,n in enumerate((64,190,1180,3610,21565,68590,409015),2):
    assert symmetric_audit(p)==n
    print('symmetric',p,n,1)
```

## 5. Next exact obligation

The conservation law for a protected interval with exterior start L_t and center-side end R_t, in a folded word with m_t ordinary pairs, is

    core_length_t = m_t - L_t - (m_t-R_t)
    m_t - m_0 = floor((epsilon_0 + sum g_t)/2)

where epsilon_0 is initial full-width parity. Any proof must bound the two actual defect fronts jointly relative to this growth budget, or create additional stock via a genuine replenishing mechanism. The rigid inverse phases give a coupled ancestry constraint, while the actual K relay shows where large regeneration is possible. Neither gives a forward nondepletion inequality: one must prove a physical return to a regenerative precursor, rather than count its initially available tiles indefinitely. The p2..8 centered audit also rules out simply replacing the chiral body by a nonconstant, reflection-symmetric, all-calendar robust short body.

Lean/lake unavailable in this session. No new Lean theorem is claimed; the exact symbolic-language-to-existence theorem is unchanged. No sorry, admit, native_decide, new axiom, or branch was added.
