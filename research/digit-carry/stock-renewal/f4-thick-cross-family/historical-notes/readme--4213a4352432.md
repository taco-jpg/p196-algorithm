# F4 thick-wall cross-family renewal census — 2026-12-31

Status: exact affine arithmetic computation with paper semantic argument; NOT Lean-verified. No decimal Lychrel seed established.

Original raw coefficient operation: for symmetric LSD-first q with positive value V(q), normalize q with initial carry 0, using d_i=(q_i+c_i)%10 and c_(i+1)=floor((q_i+c_i)/10), appending the actual final carry if nonzero. Then q'=zipWith (+) d (reverse d) and V(q')=V(q)+reverse10(V(q)). The actual full word, including any true odd middle coefficient, is used. Safety checks canonical normalized digits against their reversal.

Literal arrays:
P=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
W=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]

For k=1..4, enumerate h=P · 9^(100+u0) · W_j1 · z1^(100+u1) · ... · W_jk · zk^(100+uk), q=h·rev(h). Each u_i independently arbitrary nonnegative integer; z_i in {0,9,18}; W_j in [W,rev W,18-W,rev(18-W)]. There are 22620 distinct canonical run skeletons.

Exact symbolic implementation: represent each run length by affine vector (c,a1,...,a5). Decide strictly positive only when c>0 and every a_i>=0; strictly negative only when c<0 and every a_i<=0; identically zero iff vector zero. Other cases are UNKNOWN. For coefficient x in 0..18, the carry transition on {0,1} is constant zero, identity, or constant one, hence stabilizes after its first application; normalize first cell and remaining repeated digit exactly. Traverse normalized RLE and its reversal simultaneously, compare residual lengths by strict affine sign, emit sum of digits for their exact minimum, subtract and merge identical adjacent symbols. These operations commute with evaluation at every nonnegative integer vector. Safety follows from a differing canonical run count, symbol skeleton or strictly unequal length against the reverse. Match endpoints with the entire target canonical run list. Distinguish short fixed runs (<50) from runs with proven minimum >=50, treating any variable run of smaller minimum as UNKNOWN. Solve affine length equalities for target parameters, including division by two at the central merged run and checking mirrored occurrences; retain partial target guards. This checks original full words, not truncated seams.

Executed symbolic census through 48 clocks: 1,085,760 source steps, 45,240 source/period endpoints, 12 edges (8 nonself, 4 self), zero ambiguous branches, zero uncertain keys, zero unresolved safety cases. Exact half-stock maps at T=24 (T=48 has twice the drift):
- walls [0], digits [9,9] -> [9,18], drift (+6,-3)
- walls [0], digits [9,18] -> [9,18], drift (+6,-3)
- walls [0,1,2], digits [9,9,9,0] -> [9,18,9,0], drift (+6,-6,+6,-3)
- walls [0,1,2], digits [9,9,9,9] -> [9,18,9,0], same drift
- walls [0,1,2], digits [9,18,9,0] -> [9,18,9,0], same drift
- walls [0,1,2], digits [9,18,9,9] -> [9,18,9,0], same drift
Each target must still have all stocks >=100. The only cycles are the two self loops, each consuming 3 central half-stock cells per 24 clocks. Thus this thick grammar cannot support infinitely many consecutive 24/48-clock returns, even using cross-type edges. This is not a global f4 obstruction: thin contacts, other periods, more walls, changed collars and arbitrary reentry times remain outside the scope.

Independent ordinary integer controls: 60 unequal-stock seeds; 2880 exact steps; all 120 endpoints match; no mismatches. Separate exploratory numerical searches: 5395 random long-run inputs, 3100 f4 staggered-contact inputs, 7745 mutated-cap inputs; no positive nondepleting shape match. These are not exhaustive or proof. In the mutation scout, 188 shape returns were found, none nondepleting.

The full local C++ symbolic cross-graph source, same-family checker, Python integer controls, exploratory sources and logs are preserved in the companion conversation artifact P196_2026-12-31_research.zip. No Lean runtime was available; no theorem or axiom-audit acceptance claimed. Serotine registration hit the agent limit, so no private message was posted. Remaining constructive target: an exact physically realized thin-contact reset or different cap/collar family with all-resource nonnegative drift.
