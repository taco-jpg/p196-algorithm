# Physical partial-prefix projection for the original W20 edge

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 15313560b95d9914f312da75bc55e8793668d10d. P196 remains unresolved.

For every accepted original edge and positive observed prefix length k≤width, edge_partial_prefix derives the exact partialEdgeB. The inward carry is computed from the actual omitted reversed suffix, with the original scalar inlet. Both normalization paths come from the same complete source; no free carry is substituted. The true exterior high exit and moving consumed coefficient remain intact. Existing norm_append_eq/norm_length_eq and list equality are reused.

Historical scope note (retained): The moving target has k−1 observed cells, and the fixed target has k. The source may be the complete width, and moving k=1 yields the empty target prefix. This necessity theorem will connect the separately checked selected47..53 trace contradiction to original capsB. It alone asserts no existence, sufficient checker, fullcap exclusion or P196 verdict.

Current follow-through: [W20PrefixPhysical](physical-partial-prefix-projection.md) now supplies the actual-edge partial-prefix projection. [W20SavedPrefixCap](saved-prefix-representative-exclusion.md) uses the same actual coefficients and suffix carries to exclude the specified phases47..53 prefixes, hence exactly eight saved traceFor representatives, at every width>=5. The weaker finite certificates remain valid; this does not exclude their head masks, other triple paths, smaller widths or all caps.

Sources: [PrefixPhysical.lean](../../../lean/P196/ScalarCapChecks240/PrefixPhysical.lean). [Canonical receipt](../../research/W20PrefixPhysical/verification.json). Coordination: [issue481/comment8024797059](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8024797059). Source draft238aa19a; established ExceptionalPrefixf95869eb is imported unchanged.

The [source manifest](../../research/W20PrefixPhysical/source_manifest.json) binds this three-module suite. [Run51537000331](https://github.com/taco-jpg/p196-algorithm/actions/runs/51537000331) records its successful canonical gate. The [first failed log](../../research/W20PrefixPhysical/failed-df58.log), [first repair](../../research/W20PrefixPhysical/repair-df58.json), [later failed log](../../research/W20PrefixPhysical/failed-2c093.log), and [later repair](../../research/W20PrefixPhysical/repair-2c093.json) preserve earlier unsuccessful suite attempts; their pending statuses are historical.


Current canonical navigation: [PrefixPhysical.lean](../../../lean/P196/ScalarCapChecks240/PrefixPhysical.lean), [registry](../../../lean/registry.d/W20PrefixPhysical.json) and [passed changed-source receipt](../../research/W20PrefixPhysical/verification.json). The receipt audits three modules/eight endpoints together and records three accepted prior replay keys, not three fresh replays.