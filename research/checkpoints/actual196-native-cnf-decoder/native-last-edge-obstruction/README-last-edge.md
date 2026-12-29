# Uniform complete last-projected-edge refinement obstruction

Parent 4a2be99f66bfacda16761b6a2bd7eb972e5cff94. A stronger direct
source-prefix alias than the prior all single-edge clone exclusion:

Actual folded word at t=4 from the original 196 seed is [4,11],some14.
Virtual physical word [1,0,11],some14 has the same full last projected
source edge: compact223 prefix states [4] and [1,0] coincide, and both
last coefficients are 11. Its exact physical Link output
[2,1,3],some10 is forbidden by maximal original one-image-safe
learner54.

LastEdgeLanguage allows arbitrary refined-state representations and
arbitrary budgets so long as terminal language is determined by
previous compact projected state, last coefficient, and center.
LastEdgeStates is the stronger state-dependence condition. Both
fail original checkSparseRepair uniformly in N. Thus even ALL last-edge
indicator/selector observations simultaneously cannot repair this
skeleton (not merely each individual edge clone). It does not cover
longer ordered histories or arbitrary states / general DFAs.

Exact source LastEdgeObstruction.lean verified strict Lean4.19.0
compile, same-object official kernel replay, fresh import
#check and #print axioms; 8 endpoints, allowed axioms only. See audit
source and raw verify-last-edge.log. No conjecture proof or positive
repair; no refs changed. Parent's separate concrete cofinal sparse
rank verification continues.
