# Joint two-column cyclic separator obstruction (2027-01-02)

Status: paper proof and executed exact Python certificate, no Lean kernel receipt, no decimal existence certificate. Continues gf_pair_cycle.md and the specific moving_center.md tile.

**Result:** a fixed-coordinate period-40 strict-GF exterior connecting the mandatory three-column prefix to that tile requires at least THIRTEEN free bridge columns. Depths 10, 11, 12 are now excluded for every offset, independently of the amount of initial stock. Previous bound: ten.

## Exact joint-column projection
Use the same paired records X=(e,o) and L,R,U,D signatures defined in gf_pair_cycle.md. For two neighboring columns, a paired-column edge at phase t is labeled by (X,Y), with R(X)=L(Y), from state (U(X),U(Y)) to state (D(X),D(Y)). Its state set has 19^2=361 elements. Both reflected carry equations, both spatial interfaces and both F returns are preserved; more precisely the interface between X and Y preserves both directions of carry and the inner G equation, while the remaining outer G interface is checked by the neighboring constraint. This is a joint two-column relaxation, not a completed cap. There are exactly 29,600 nonempty classes obtained by grouping a common spatial signature and both pairs' source and target coefficients.

Given the current domains, keep a class only when both column masks intersect their respective domains. Parallel edges with equal source and target may be merged by taking the union of the two projection masks: each retained individual record has some compatible record in the other column, and both records have the same fixed source/target states. Thus merging does not invent support for either individual record.

Cut the cyclic 20-layer graph at any phase. Let A_t(s) be the set of cut states that can reach s at layer t, computed by exact unions on incoming edges, beginning with singleton sets at cut states. Let V={s:s in A_20(s)}. Initialize B_20(s)={s} for s in V and empty otherwise. Backward propagation retains an edge (s,d) at layer t exactly when A_t(s) intersects B_(t+1)(d). A witness is a forward path and a backward path to the same cut state, concatenated through this edge. Conversely any closed path supplies this witness. The implementation propagates B_(t+1)(d) into B_t(s) only for retained edges; this remains exact for the support decision because a genuine closed path is never discarded, and every retained backward label still describes a real path, even if not every label is forward reachable at that intermediate state. Taking the unions of retained edge masks gives exactly the per-variable projection of the closed two-column paths.

Apply these projections after the prior single-column fixed point, iterating with the original spatial and single-column temporal relations. Every global assignment survives each projection, so any empty domain is a rigorous refutation. The worklist terminates because finite domains only shrink. No numerical approximations, log-density or trajectory horizon inference.

## Phase-rotation reduction
The tile offset j and prefix offset h transform as (j,h)->(j+1 mod 10,h+2 mod 4) when the cyclic GF-pair index is shifted forward by two. The tile row indices floor((2t+1)/4) and floor((2t+2)/4) both increase by one, and the three-column prefix phase index increases by two. All other constraints are invariant under this rotation. Therefore the four cases (j=0,h=0..3) represent all 40 offset choices exactly, with ten distinct members in each rotation class.

## Executed certificate
Run joint_gf_cycle.py separately at depth 10, 11, 12. The four representative cases all refuted:
- depth 10: processed constraints 786,790,788,786
- depth 11: 998,999,998,999
- depth 12: 1314,1347,1320,1342

Together with prior certificates this excludes all 520 depth/offset cases for depth 0..12. Depth 13 and arbitrary bridge lengths remain undecided. There is no inferred finite seed or autonomous width replenishment. Calendar remains T=40, G=20, 2G-T=0. The previous central root and tile remain conditional on a matching exterior; no physical full-width orbit was constructed.

The next direction is to retain the entire shared intermediate-column temporal profile (rather than its single-record marginals) when composing two-column paths, or seek a different center-generated tile for a shorter exact constructive connection. The present projection is exact for its specified strip, not for arbitrary many columns.

Lean 4.19 unavailable locally; JointGFCycle.lean.txt is a source-only generic relational path-splitting draft, not a check of the enumeration. Serotine registration returned AGENT_LIMIT. Current root README on main explicitly reports no accepted existence certificate. No all-time claim.
