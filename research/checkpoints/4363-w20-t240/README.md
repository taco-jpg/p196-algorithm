# W20/scalar T240 construction checkpoint

Status: **UNDECIDED**. No accepted junction, decimal Lychrel instance, or P196 verdict.
Research source is deliberately outside the verified main Lean tree.

## Exact target

Base10, actual overflow clock [1,0], 240 physical rows, moving-cut mask [1,0,0,0].
The W20 exterior is the unchanged first p8_scc fixture. The scalar rows are
[8,16,14,10,2,4]. Every edge retains the actual low/high carry exits, both boundary
output equations, source bounds, 和 the literal239→0 return. A complete candidate
would move each cut60 coefficients (three W20 tiles), with zero scalar-length
gain. Initial scalar length2 follows2,1,1,2 by phase mod4 和 stays positive.

The prior general length/mod9 ledger is credited unchanged. The retained physical
query was T312/J16 UNKNOWN; MultiCounterJunction's selected1/4-velocity cells cover
widths at most10. This checkpoint starts width11; no old cell is restarted.

## Actual work retained

- csp.js contains the exact finite-domain formulation, generalized arc consistency,
  deterministic complete depth-first procedure, 和 cursor restoration.
- checkpoint.json is the actual incomplete width11 cursor:24973 branches,
  13986 contradictions, depth518. UNKNOWN establishes no exclusion.
- solve.py imports the original moving_scalar_seam.py constructor 和 its
  independent integer validators. It changes the target to240/mask1000.
- T240Spec.lean specifies the actual normalization checker without free inward
  carries. It asserts no existence theorem. Compilation/replay are pending until
  an actual matching CI receipt is available.

The two formulations are intended to express the same physical window predicate.
A formal equivalence proof between the solver encoding 和 Lean checker is absent.
A candidate must pass the Lean checker; an UNSAT solver result alone is not a Lean
theorem. Full template soundness must reuse the established P8/MultiCounter
framework, rather than treating this unfinished specification as an all-time proof.

## Recovery 和 publication

Baseline f0226331937874c910faa84d6bf48c4f426e94a3.
Claim: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021378135
Run node research/checkpoints/4363-w20-t240/csp.js to reconstruct the exact retained
path 和 continue from the next untried branch. The output cursor is
checkpoint-next.json; preserve it before another continuation.
The isolated branch workflow compiles/replays the specification 和 runs the new
width11/width16 formulas with separate120s/600s solver limits. It touches no main
publication state. A timeout stays UNKNOWN. No initial local compile was possible
because the workspace went offline.
