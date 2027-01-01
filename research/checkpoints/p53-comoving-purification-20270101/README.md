# P53 comoving six-column purification — 2027-01-01

Status: paper proof and executed exact finite graph checks, not Lean checked and not an existence witness. Intake main 8ee1b205642b1d5882b8395927db30c52a9df303 explicitly remains unresolved. Read the requested terminal-scalar-front checkpoint 2988f90fd609a1841e5451016ae96a8bb506e15d.

## New all-period / nonperiodic obstruction

Attempted construction: a physically nondepleting interface between the actual P53 Opp9 exterior and evolving internal stocks, especially the even scalar cycles, without requiring a returning collar. The recovered literal exterior from delayed-return-stock-seam/anchor.py at 5de2c48be8be1bdd8c0cbe01f3f9a175727ffa72 returns after 12 clocks, low port L=100101011010, high port 1-L, actual overflow g=100010001000.

Let q be the raw mirrored coefficient profile; u and v are its physical forward and backward normalized digits. F emits u_i+v_i; G emits u_i+v_(i-1). Move the coordinate origin right by one at every second G. This equals the change in the number of physical folded pairs for the corresponding initial parity. The moving frame has a 24-phase schedule: F, unshifted G, shifted G. Shifted G emits v_i+u_(i+1). At a cut preceded by the uniform Opp9 left stock at both source and target times, low input is L and outgoing high is 1-L. Unshifted G uses preceding high digit 9L. Shifted G must preserve the preceding nine, requiring u_0=9(1-L).

For K columns, enumerate both possible right high carries, require the true left outgoing high, and compute emitted digits. On shifted G the final new coefficient is v_(K-1)+d; enumerate actual possible next coefficients a=0..18 and high bits b=0,1 such that floor((a+b)/10) is the chosen right high carry, and d=(a+low_out)%10. This is a necessary local relation, with arbitrary right suffix allowed.

Construct a phase/prefix graph and retain cyclic SCCs, then extend those vertices by one coefficient. An infinite temporal path eventually remains in an SCC of each finite graph. Thus for each fixed K its prefix eventually survives every stage through K. This is eventual SCC membership, not a claim about its initial vertices. For both parity phases the exact retained counts through K=6 are 78,178,303,556,803,803. Non-nine first-column counts are 54,83,63,103,69,0. Depth-six candidates=15257, transition instances=24271, cyclic SCCs=6. Independent C++ and Python NetworkX implementations agree. Therefore any permanent Opp9 left tail in the comoving frame purifies the first column to nine permanently after finite time. Advance the cut by one: a permanent nine propagates the same low/high carries and pending digit, so induction purifies each fixed finite prefix. No temporal period or collar width bound is used.

The existing front-speed rank e5114719574802b03917fb7d29576a41c1569f77 (blob 95fd966e009a7e612e0d4d74bd6f8b4a53452081) was freshly replayed in independent JavaScript: all 131587 inequalities passed, 39000 vertices, potential [-17,0]. Its inequality D(next)<=D(old)+8*shift-1, with zero-cost hub edges, implies 8(a(t)-a(0))>=t-17 for a physical first non-nine front retaining the ports. The comoving displacement is t/8+O(1). Thus the front has a uniform lower bound in moving coordinates, and the true center gives a uniform upper bound if the front persists in the folded pairs. Choose a fixed moving cut strictly before this lower bound, after finite time beyond the bounded exterior. An indefinitely separated even scalar stock at the true center can be locally extended to an infinite scalar tail: its forced carries and actual optional even center coincide with the scalar background. The new purification theorem contradicts a non-nine front remaining in a fixed finite interval. This excludes arbitrary temporal behavior of this separated P53 Opp9-to-even-scalar architecture, including nonperiodic collars. No claim for general changing ports, disappearance of the stock, arbitrary-center transfer, or other exteriors. A bounded-position front with a coherent infinite local extension is also excluded.

## Reproducible independent graph

Run the following standalone Python with NetworkX 3.x. The edge count includes duplicate transition instances. Both phases must give the identical stated counts.

```python
import networkx as nx
L="100101011010"
def norm(q,c):
    a=[]
    for x in q:
        c,d=divmod(x+c,10);a.append(d)
    return a,c
def edges(q,t,phase):
    l=int(L[t%12]); h=1-l
    g=0 if t%4 else 1+(t//4+phase)%2
    u,lo=norm(q,l)
    if g==2 and u[0]!=9*(1-l):return
    for hi in (0,1):
        w,out=norm(q[::-1],hi);v=w[::-1]
        if out!=h:continue
        if g==0:yield tuple(a+b for a,b in zip(u,v))
        elif g==1:yield tuple(a+b for a,b in zip(u,[9*l]+v))
        else:
            for d in sorted({(a+lo)%10 for a in range(19) for b in (0,1) if (a+b)//10==hi}):
                yield tuple(a+b for a,b in zip(v,u[1:]+[d]))
for phase in (0,1):
    old={(t,()) for t in range(24)}
    for K in range(1,7):
        cand={(t,q+(a,)) for t,q in old for a in range(19)}
        G=nx.DiGraph();G.add_nodes_from(cand);count=0
        for t,q in cand:
            for v in edges(q,t,phase):
                target=((t+1)%24,v)
                if target in cand:G.add_edge((t,q),target);count+=1
        parts=[c for c in nx.strongly_connected_components(G) if len(c)>1]
        old=set().union(*parts)
        n=sum(q[0]!=9 for t,q in old)
        print(phase,K,len(cand),count,len(parts),len(old),n)
        assert len(old)==[78,178,303,556,803,803][K-1]
        assert n==[54,83,63,103,69,0][K-1]
```

## Executed verification and next target

12000 independent ordinary decimal integer steps checked physical prefix projection, including 1500 moving shifts and 5987 odd sources. Independent NetworkX graph and C++ graph matched. Fresh independent JavaScript replay of the existing rank checked all inequalities. The earlier delayed-return-stock-seam report already contains the T24 spatial FIFO graph (260571 states at phase0); our reproduction of that graph is not claimed as new. T48 shift6 bidirectional exploratory searches for scalar6 and2 reached 2000000 combined states; no independent T48 graph exhaustion claimed. The new all-period result makes repeating those searches for this separated profile unnecessary.

Lean executable unavailable; no kernel verification or accepted witness. Original operation and definitions unchanged. Next constructive target: alternate actual exterior calendars with a nonzero recurrent comoving front, using this exact pruning as a synthesis filter rather than searching longer fixed P53 periods.
