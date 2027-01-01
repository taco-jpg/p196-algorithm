# Joint stock inventory synthesis and exact single-stock rank (2027-01-01 UTC)

**OPEN. No Lychrel seed. Exact arithmetic certificates for the exported guarded graph; not Lean-verified.** This follows [overlap splicing](../overlap-splice-20270101/README.md) and [free-calendar quotient](../free-calendar-periodic-quotient-20261231/README.md). The main README still marks the existence problem unresolved.

## Construction search
For each sampled physical edge e:u→v let a,b be its reference inventories, f(i) the destination stock of source i (or -1 for a disappearing stock), p_i the source period, r_j the destination period, and F_i its floor. The exact guarded candidate transition is y_j=b_j+sum_{f(i)=j}(p_i/r_j)(x_i-a_i), x_i≥F_i, y_j≥0, with x_i=a_i=F_i when f(i)=-1. The graph retains all true-center and skeleton labels of the previous source. No presumption of a fixed temporal calendar.

Rather than sample a bounded closed walk, consider all edge multiplicities m_e≥0 and aggregated source and destination physical-column inventories. Normalize sum m_e=1, conserve visits, write source inventory as p_i F_i m_e+z_ei for each live stock, and destination inventory as r_j b_j m_e+sum_{f(i)=j}(p_i(F_i-a_i)m_e+z_ei). Dead source stocks are fixed. Impose nonnegative inventory at every edge and aggregate destination minus source inventory at each node/stock equal to nonnegative surplus. This relaxes integrality, path ordering, and the requirement that surplus be confined to the actual start and survive subsequent laps. Every genuine self-covering walk gives a feasible point by summing its inventories and dividing by its length. Thus infeasibility excludes every such walk in the specified SCC, independent of length and initial reserves.

All five initial SCCs have exact integer Farkas certificates: M^T y≥0, b^T y=-1, checked using Fraction arithmetic. A surprising stronger result: each node's dual has exactly one nonzero stock weight. Extract R(u,x)=w_u p_i x_i+c_u, with w_u positive and c_u a fixed integer. For each edge, substitute the affine map: R(u,x)-R(v,y) is affine in x. Its coefficient on every free source inventory is nonnegative, and its value at the coordinate floors is at least one. Dead coordinates are fixed. Thus it decreases strictly at EVERY valid edge, not only at completed macros. Since inventories are nonnegative and the finite graph bounds offsets below, an infinite execution confined to any of these sampled SCCs is impossible. Every infinite path in a finite directed graph eventually stays in one SCC. This is stronger than exclusion of arbitrary-length self-covers and does not rely on a finite path bound, solver correctness, or a numerical tolerance. It applies only to the exported guarded maps, not to all possible decimal dynamics or alternative transport choices.

Use this rank to select the stock to perturb at each core node, including near-depletion, replenishment and coupled neighbor variation. Preserve exact skeleton on expansion, follow genuine normalization for 96 steps, and recompute the core and ranks. All 2,475 targeted starts retained their skeletons; 237,600 additional transitions produced a 211-node core with 18 branching vertices. The enlarged SCCs again admit integer single-stock ranks. The selected obstructing stock changes in the first SCC, so the first certificate was not merely copied. No regenerative return emerged.

## Results
Initial: 103008 transitions, 55098 nodes, 55220 deduplicated edges, core 208 vertices / 251 edges / 16 branching vertices. SCC vertex/edge counts 51/62, 77/104, 30/33, 26/28, 24/24.
Targeted: 237600 additional transitions; core 211 vertices / 257 edges / 18 branching vertices. SCC counts 54/68, 77/104, 30/33, 26/28, 24/24. All ten SCC instances have exact integer Farkas certificates and direct rank checks. Direct rank minimum drops in first enlarged SCC: 53 edges drop ≥1, 3 ≥2, 5 ≥6, 7 ≥7 (these are disjoint exact floor-drop classes). All other SCCs retain their former direct drop checks. 2242 signed perturbation controls on enlarged core edges passed both full coefficient-row equality and independent Python arbitrary-precision ordinary reverse-and-add with true center and nonpalindromicity.

Exact local export SHA256:
- core.txt 28a971194b8be3039cd65d6d489aac730e91f01bda58337455d84202bcae0a07
- core_targeted.txt 05de78b627fe0ea93ca67759aac6f0290db490ca70acb8975a2eef30d1fa1301
- rank_core.txt cb18bd46869ac59e96f81b160ad3e57b8e748b1a7a4f2694e48c8abcc7191019
- rank_core_targeted.txt 6c496593b1e6254af1c902f577c6594f4e3a4c7b1d26504bf756d2e837163d24

## Reproduction
Local exact-source archive includes both exporters, input graphs, solver outputs, rank files, integer control data and logs. Repository exporter adapts the earlier checked-in splice source (relative scout include). Run from this directory, with Python scipy/networkx and C++17:
```sh
g++ -O3 -std=c++17 export_core.cpp -o export_core
rm -f rank_focus.txt
./export_core 12 0 30 400 100 0 1000
python aggregate.py core.txt
python - <<'PY'
import aggregate,json
from fractions import Fraction
E,G=aggregate.read('core.txt')
with open('rank_focus.txt','w') as f:
 for C in json.load(open('core.txt.json')):
  es=[e for e in E if e[0] in C['edges']]
  M,b,V,R=aggregate.model(es);y=list(map(Fraction,C['dual']))
  for k,i in R.items():
   if k[0]=='stock' and y[i]:
    print(k[1],k[2],-y[i],-y[R['visit',k[1]]],file=f)
PY
./export_core 12 0 30 400 100 0 1000
python aggregate.py core_targeted.txt
python - <<'PY'
import sys
sys.set_int_max_str_digits(0)
def val(q,c):
 q=[ord(x)-65 for x in q];c=int(c)
 assert q and q[0]>0 and all(0<=x<=18 for x in q)
 assert c==-1 or 0<=c<=18 and c%2==0
 raw=q+([] if c==-1 else [c])+q[::-1]
 n=0
 for x in reversed(raw):n=n*10+x
 return n
count=0
for line in open('controls.txt'):
 a,c,b,d=line.split();x=val(a,c);y=val(b,d)
 r=int(str(x)[::-1]);assert x!=r and x+r==y;count+=1
print('integer checks',count)
PY
```
LP dual choice can vary by solver version, affecting the targeted order; saved exact archive preserves the actual ranks. No Lean executable available locally. Serotine status authenticated, but did not report free registration slots; prior registration was rejected, no new agent stopped or registered.

## Next constructive direction
The rank demonstrates a structural depletion bottleneck in the currently observed contact architecture, even under arbitrary splicing. Further random closed-walk sampling in this graph is futile. Seek an alternative stock decomposition/transport where one source's period can regenerate the *specific obstructing lineage*, or a new physical excursion joining a different skeleton and returning with a compensating rank gain. Preserve its guards and all-time physical induction. Do not treat the present rank as global.
