# Complete short moving-stock catalogue and extremal constant rigidity (2027-01-02)

Status: exact finite graph computation and paper deductions; not Lean checked; no Lychrel certificate. Distinct pivot away from increasing depth of the period-40 bridge. The previously established period-40 bound is preserved.

## Full short-cycle classification

Use the exact true-center four-clock profile graph in moving_center.py. For a spatially periodic stock with a four-clock return in moving coordinates, the fixed-coordinate shift after 4k clocks is k columns. Thus a fixed-coordinate macro of 4k clocks requires a closed spatial walk of length k in this graph, not merely a simple cycle. The mandatory strict-GF exterior cycle requires k even. Enumerate all length-k closed walks for k=2,4,6, including repeated vertices, modulo cyclic rotation. The enumeration uses the smallest vertex as start and retains all paths through vertices >= that start; canonical rotation removes duplicates. Every closed walk has such a rotation, and the search checks every edge.

Results:
- k=2 and k=4: exactly four constant walks, IDs 0,100,207,307; no nonconstant periodic stock.
- k=6: exactly 18 cyclic classes: four constant walks, ten primitive length-three, four primitive length-six. No additional nonsimple primitive-six classes.

Therefore 24 clocks is the least compatible fixed-coordinate macro for a **nonconstant** spatially periodic four-clock moving-center stock, irrespective of exterior depth. This does not exclude constant stock or a moving center with a longer intrinsic temporal period. The fourteen nonconstant classes are the complete inventory for a 24-clock construction in this family. This is not a claim that the required exterior exists.

In particular C=(141,415,642) is a primitive length-three closed walk whose first profile is already a genuine center root. Its center-outward rows are
    8,14,8
    13,13,16
    8,8,14
    13,16,13
No separate central transition cap is required for this cycle. In fixed coordinates take phase P[C[(j+floor((t+1)/4)) mod 3]][t mod 4]. Over 24 clocks the center produces six extra paired columns, the true width grows by 12, and 2G-T=0. The fixed exterior must return after 24 clocks and match all these ports. The existing moving_center.md conditional inductive consumer applies with 6 additional paired columns instead of 10. Source splitting and outer 17/8 nonpalindrome criterion are unchanged. No such exterior has been found; no physical infinite orbit is claimed.

## Arbitrary-depth obstruction for two constant stocks

The constant zero and 18 profiles (IDs 0 and 307) cannot be joined to the mandatory strict-GF exterior by ANY finite bridge, even if the exterior is allowed a nonperiodic temporal schedule under strict GF, provided the constant tile holds at every clock. This excludes two entire families, not merely a depth or finite horizon.

Use the exact records Z=(q,a,b,u,v) with u=[q+a>=10],v=[q+b>=10] and the F,G equations in moving_center.md. For q in {0,18}, put e=q/18, I=(q,e,e,e,e). For an outward neighbor O at a G clock the shared ports force O.u=e, O.b=e; g(I,O)=q forces O.q=q and O.v=e. Only O.a can vary. This is checked by the two possible outgoing carries, or directly by the 76-record enumeration. At the intervening F clock its next G coefficient is q and the shared ports likewise force O.u=O.b=e; f(O)=q uniquely gives O=I. Thus the outer column has coefficient q at every clock. At any G clock where there is yet another outward column A, its ports satisfy A.u=O.a, A.b=O.v=e; the equation g(O,A)=q has no solution if O.a!=e. Hence O=I at every G clock as well. Induct outward through every nonterminal column. The last column must still have coefficient q at every G clock, contradicting mandatory head 17. This uses only local exact equations, never a statistical approximation. The constant 6/12 and 12/6 cycles remain possible and are not covered.

## Evidence and scope

short_stock_catalog.py regenerates the graph, checks all closed walks of lengths 2,4,6 and the exact two-layer constant-port identities. The same graph enumeration was executed locally with Python; counts 4/4/18 (primitive classes 4/10/4) and the center root and tile rows were obtained. The prior single-column full-cycle support projection adapted to 12 GF pairs excluded all 14 nonconstant classes with all four prefix phases at depths 0..5; this secondary finite computation is not used as an all-depth claim. A direct bitvector solver attempt for one depth-13 period-24 alternative returned unknown (timeout), not UNSAT. No accepted exterior or existence certificate. Lean 4.19 binary absent; source-only local identity draft supplied separately, not kernel checked. Serotine registration rejected AGENT_LIMIT. Current main root README explicitly says P196 remains unresolved.

Next owned target: the fourteen 24-clock alternatives (particularly root-on-cycle candidates), and the still-unexcluded constant 6/12 stock with longer exterior periods. Do not conflate fixed-coordinate macro period with intrinsic moving period or infer closure from rank neutrality. The complete certificate still requires true terminal, matching exterior, moving center and all-time safety.
