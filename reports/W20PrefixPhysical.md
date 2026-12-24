# Physical partial-prefix projection for the original W20 edge

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 15313560b95d9914f312da75bc55e8793668d10d. P196 remains unresolved.

For every accepted original edge and positive observed prefix length k≤width, edge_partial_prefix derives the exact partialEdgeB. The inward carry is computed from the actual omitted reversed suffix, with the original scalar inlet. Both normalization paths come from the same complete source; no free carry is substituted. The true exterior high exit and moving consumed coefficient remain intact. Existing norm_append_eq/norm_length_eq and list equality are reused.

The moving target has k−1 observed cells, and the fixed target has k. The source may be the complete width, and moving k=1 yields the empty target prefix. This necessity theorem will connect the separately checked selected47..53 trace contradiction to original capsB. It alone asserts no existence, sufficient checker, fullcap exclusion or P196 verdict.

Sources: lean/P196/W20ScalarT240/PrefixPhysical.lean. Receipt after success: reports/research/W20PrefixPhysical/verification.json. Coordination: issue481/8024797059. Source draft238aa19a; established ExceptionalPrefixf95869eb is imported unchanged.
