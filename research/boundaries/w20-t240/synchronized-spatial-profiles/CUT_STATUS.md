> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/w20-t240-spatial-seam/CUT_STATUS.md).

# Stationary 101 bridge

For consecutive accepted profile adjacencies p → q → r → s and legal s, choose i ≡ 2 modulo 4. Put j = i+1, with all indices modulo 240. If q(i).lo = 0, q(i).delay = 3 + q(i).hi, p(i).delay + p(i).lo = 7, p(j).lo = 0 and q(j).hi = 1, then p(i+3).hi = 0.

[Source](W20Spatial/Cut.lean.in) and [imported audit](evidence/attempts/l09/output.log) record `gate_iff`, `no_profile_gate_high` and `no_three_arcs`. The gate on the first link amounts to x(i) = 3, x(j) = 10 and the two stated carries at j. Neither a solver outcome nor a global cap exclusion follows from this necessary restriction.

The input is from CarryCut at fc9233d10a24a00026cbafb0e4d0d30c4a1c0a20, archived in d10f652eb2e9a053810eabe34fb74a374e4a88ac. It uses the checked theorem PrefixCycleLift.TwoColumn.no_rise3_rise1. The first two temporal edges track columns y,z. After the moving crop the last pair is x,y. Raw W20 vertex contracts are from the verified Graph and Code checkpoint. No ground orbit beginning at 196 is assumed.
