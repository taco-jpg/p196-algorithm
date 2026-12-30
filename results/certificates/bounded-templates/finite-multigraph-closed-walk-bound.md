# Exact finite-multigraph closed-walk bound

**LEAN-VERIFIED.** Converts [REPORT_201](../../../reports/certificates/bounded-templates/decidability-paper.md) Theorem201.4 and all its stated positivity variants.
For E edges and integer weights bounded by D, every qualifying nonempty closed walk has a qualifying walk of length at most ((E+1)*max(1,D))^(E+1).
The theorem uses the actual finite directed multigraph and Chain relation, retaining parallel edge labels, repeated traversals, the original starting vertex and complete edge support.
Ordered-list determinant algebra proves Cramer divisibility, the maximal-minor/kernel alternative and the exact factorial/power determinant bounds.
A finite active-set argument constructs a full-rank rational feasible point while preserving a strictly positive common margin.
Determinant scaling gives positive integer multiplicities with total K at most the exact source bound, preserving every selected strict weight coordinate.
Actual traversal counts supply all vertex-incidence equations; the reconstructed edge-copy list is balanced and retains every supported edge.
A proved maximal-trail/splicing argument produces an actual Euler walk that is a permutation of all copies, with no connectivity or Euler witness assumed.
Nonnegative, specified-positive, some-positive and all-positive totals are covered, including zero-coordinate and zero-weight-bound cases.
No larger replacement cutoff, Theorem201.5 finite search/threshold claim, concrete decimal certificate or196 conclusion is asserted here.
Lean: `lean/P196/Certificates/Graphs/ClosedWalkBound/`; registry: `lean/registry.d/certificates/graphs/closed-walk-bound/ClosedWalkBound.json`; [proof coverage](../../../reports/certificates/bounded-templates/finite-multigraph-closed-walk-bound.md).
