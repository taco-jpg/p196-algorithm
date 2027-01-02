# All-width cap obstruction for bounded effective middle precision <=6

2027-01-01. PAPER PROOF reduction + COMPUTED finite graph decisions. No Lean kernel replay or decimal existence claim. Continues normalized-middle-physical-return-20270101.md and the original global-binary-carry-nonclosure-20270101.md at d0c384a524a19522b45249c5908c39fd1d463bca.

## Exact cap projection, independent of actual cap length

Use the preceding opposite-sign three-lump notation, d=10^p, X=A-1+e, Y=C+ed, e=[C<0]. Then X'=X+R_p(Y)+e', g=[X'>=d], d'=10^g d, Y'=Y+R_p(X)-d+e'd'. All widths here are the actual cap precision; these identities apply to admissible physical steps, not arbitrary clock schedules.

For any k<=p let D=10^k, a=Y mod D, b=floor(X/(d/D)). These are the low k tail digits and top k head digits. The exact necessary projected transition is
    a'=(a+R_k(b)) mod D,
    h=b+R_k(a)+c, c in {0,1}, floor(h/D)=g,
    b'=h mod D                      if g=0,
    b'=D/10+floor((h mod D)/10)     if g=1.
Indeed the low k digits of Y' are unchanged by both multiples of d; the high k columns of X+R_p(Y)+e' have a single binary incoming carry c. For growth the new leading digit is exactly 1 and the last of the old high k digits is discarded. This does not guess or constrain the middle carry beyond allowing both binary values. The projection of a deeper true cap edge to a shallower one is again a true projected edge: this follows by doing ordinary column addition on the discarded column, including the growth shift. Thus refining a necessary graph cannot exclude actual paths.

The cap scaling A -> 100^j A, B -> 10^j B, p -> p+2j, C unchanged preserves the effective middle precision and the first k digits of X and last k digits of Y whenever the smaller p>=k (X gains trailing 2j digits all equal to 9(1-e)). Consequently a repeating growing macro may be unfolded into the monotonically increasing precision description; the algebraic scaling identity from the preceding checkpoint ensures the same transitions under unfolding. More generally the obstruction applies to arbitrary nonzero opposite-sign paths in this grammar, permitting these exact rescalings. It does not claim exclusion of paths which switch to a different signed representation or allow the middle to vanish.

## Immediate all-width exclusions of the two previously proposed calendars

At k=1 the eight-clock word 10010000 has exactly 24 macro edges. Their sources are (a,b)=(a,11-a), 2<=a<=9; each has exactly the three targets (8,8),(8,9),(9,9). Source and target sets are disjoint. Thus even two consecutive laps are impossible at ANY cap precision p>=1, regardless of cap return or rescaling. The nine-clock word 101000000 has no macro edges at all. Both results are on the physical cap projection, not the abstract middle alone. In particular the previously found single eight-clock physical middle return cannot be repeated using different caps.

## Stronger bounded-middle exclusion

Set m=p-2v, w=|B|/10^v, s=sign(B), v=v10(B). The exact middle recurrence from the prior checkpoint is
    F=w-1+R_m(w-1)-(10^m-1),
    l=v10(F), u=|F|/10^l,
    (m,w,s)->(m+g-2l,u,s sign(F)).
We retain only F!=0, 1<=m<=M, 1<=w<10^m, 10 does not divide w, 11 divides w. Divisibility is necessary eventually for a growing physical path: whenever p is even, F_p(z)=0 mod 11 by alternating reversal; when p is odd F_p(z)=2z mod 11. A genuinely growing orbit visits an even p in the unfolded precision, after which 11 divides B forever, and hence w. Width grows infinitely often since positive original reverse-and-add strictly increases the integer. Rescaling preserves this parity and physical width change.

Construct the finite normalized middle graph, retain its cyclic strongly connected components (SCCs), and take its product with the k=1 cap projection above. Retain only cyclic SCCs containing a growth edge. Refine those SCCs at k=2, then k=3, using the projection consistency on each edge. This is sound: an infinite path in any finite graph eventually lies in one SCC; infinitely many growth edges imply an internal growth edge. Because unfolded p increases without bound, any fixed k eventually satisfies p>=k, so the refined path is present in the retained graph. Zero-growth SCCs cannot support the physical orbit indefinitely. At M=6 the final refined graph has no directed cycle at all.

Executed counts (incident vertices, distinct directed edges; no multiplicities for carry choices):
* M=5 normalized middle: 18164, 21582, cyclic SCC sizes [650].
* k=1 product on the 650 SCC: 49016, 78220, cyclic sizes [12,18,4]. Only the 12 is growth-bearing.
* k=2 refinement of the 12: 926,1240, no cyclic SCC.
* M=6 normalized middle: 181640,215998, cyclic sizes nine times 44, once 1704, once 4.
* The 44 and 4 SCCs have no growth-bearing k=1 product SCC. On the 1704 SCC, k=1 product: 131962,208170, cyclic sizes [260,4,18], only 260 growth-bearing.
* k=2 refinement: 21436,30560, one growth-bearing SCC of size 152.
* k=3 refinement: 11862,16700, no cyclic SCC.

Thus within the stated nonzero opposite-sign grammar an all-time growing path cannot eventually keep effective middle precision <=6. It must attain m>=7 infinitely often or depart this grammar. This is stronger than excluding fixed cap returns: variable calendars and changing exterior coefficients are allowed. This is NOT a proof that no decimal Lychrel seed exists, nor does it cover unrestricted middle precision. The next constructive target must allow excursions to m>=7 or a different mechanism.

## Reproduction (Python 3 + networkx)

```python
import networkx as nx
from collections import Counter
def cyclic(G):
    return [s for s in nx.strongly_connected_components(G)
            if len(s)>1 or any(G.has_edge(v,v) for v in s)]
def positive(G):
    return [s for s in cyclic(G)
            if any(d['g'] for _,_,d in G.subgraph(s).edges(data=True))]
def rev(x,k):
    return int(str(x).zfill(k)[::-1])
def cap(a,b,g,k):
    D=10**k
    aa=(a+rev(b,k))%D
    for c in (0,1):
        h=b+rev(a,k)+c
        if h//D==g:
            yield aa,(D//10+(h%D)//10 if g else h%D)
def middle(M):
    G=nx.DiGraph()
    for m in range(1,M+1):
        for w in range(11,10**m,11):
            if w%10==0: continue
            F=w-1+rev(w-1,m)-(10**m-1)
            if not F: continue
            u=abs(F); l=0
            while u%10==0: u//=10; l+=1
            for g in (0,1):
                n=m+g-2*l
                if not (1<=n<=M and u<10**n and u%11==0): continue
                for s in (1,-1):
                    G.add_edge((m,w,s),(n,u,s*(1 if F>0 else -1)),g=g)
    return G
def report(G):
    print(len(G),G.number_of_edges(),Counter(map(len,cyclic(G))),
          Counter(map(len,positive(G))))
def product(G):
    H=nx.DiGraph()
    for u,v,d in G.edges(data=True):
        g=d['g']
        for a in range(10):
            for b in range(10):
                for aa,bb in cap(a,b,g,1):
                    H.add_edge((u,a,b),(v,aa,bb),g=g)
    return H
def refine(G,k):
    J=nx.DiGraph()
    prev=10**(k-1)
    for (u,a,b),(v,aa,bb),d in G.edges(data=True):
        g=d['g']
        for i in range(10):
            for j in range(10):
                x=a+i*prev;y=b*10+j
                for low,high in cap(x,y,g,k):
                    if low%prev==aa and high//10==bb:
                        J.add_edge((u,x,y),(v,low,high),g=g)
    return J
def descend(H,k):
    report(H)
    if k==3:
        assert not positive(H)
        return
    for s in positive(H):
        descend(refine(H.subgraph(s),k+1),k+1)
for M in (5,6):
    G=middle(M);report(G)
    for s in cyclic(G):
        descend(product(G.subgraph(s)),1)
for gs in ([1,0,0,1,0,0,0,0],[1,0,1,0,0,0,0,0,0]):
    E=set()
    for a in range(10):
        for b in range(10):
            S={(a,b)}
            for g in gs:
                S={z for x,y in S for z in cap(x,y,g,1)}
            E.update(((a,b),z) for z in S)
    print(gs,len(E))
    assert not ({x for x,y in E}&{y for x,y in E})
```

Independent direct-cap arithmetic audit: 55,000 random X,Y pairs across p=1..11, seed 196; 150,000 checks of k=1..min(3,p), all passed. This is a consistency audit; all-width soundness is the column proof above. The finite decisions used networkx SCC, not Lean. No original definitions or checkers changed.

## Small Lean draft (not compiled; finite projected calendar statements only)

```lean
import Lean
namespace SignedMiddleCapDraft
def states : List (Nat × Nat) :=
  (List.range 10).flatMap fun a => (List.range 10).map fun b => (a,b)
def step (g : Nat) (z : Nat × Nat) : List (Nat × Nat) :=
  ([0,1] : List Nat).filterMap fun c =>
    let h := z.1 + z.2 + c
    if h / 10 = g then
      some ((z.1 + z.2) % 10, if g = 1 then 1 else h % 10)
    else none
def lap (gs : List Nat) (z : Nat × Nat) : List (Nat × Nat) :=
  gs.foldl (fun zs g => zs.flatMap (step g)) [z]
def eight : List Nat := [1,0,0,1,0,0,0,0]
def nine : List Nat := [1,0,1,0,0,0,0,0,0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem eightTwice :
    (states.flatMap (lap (eight ++ eight))).isEmpty = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem nineOnce :
    (states.flatMap (lap nine)).isEmpty = true := by decide
end SignedMiddleCapDraft
```

The Lean fragment is a draft of the small finite calendar exclusions, not a formalization of the physical projection or the larger SCC computation. Lean 4.19.0 is not installed in the local runtime. Serotine registration returned AGENT_LIMIT; no private post was made. No paid credits or prohibited proof shortcuts used.
