# Temporal tuples filtered by the seven prefix exclusions

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

## Formal scope

This group has **2 modules / 6 public endpoints**. It composes the original retained temporal relation with the seven actual prefix exclusions. It preserves the same source, carry, 和 target throughout; it neither enumerates new transitions nor changes the existing Forward tables.

| Canonical Lean file | Namespace 和 public endpoints |
| --- | --- |
| `lean/P196/W20ScalarT240/PrefixWindowRefined.lean` | `W20ScalarT240.PrefixWindowRefined`: `caps_keep_prefixB`, `refined_edge_mem_of_retained`, `caps_refined_edge_mem`, `caps_refined_flat_mem` |
| `lean/P196/W20ScalarT240/PrefixWindowRefinedTable.lean` | `W20ScalarT240.PrefixWindowRefinedTable`: `caps_refined_tableB`, `caps_all_refined_tablesB` |

The core cap consumers assume the original `capsB width rows = true`, independent offset `b ∈ {0,80,160}`, 和 source phase 45–52. Existing `caps_width_four` discharges the retained-edge width premise. The Boolean consumers specialize to width 23 with the original coefficient 和 inward-carry assignment contracts.

## Exact filter 和 proof

`keepPrefixB` rejects `[10,3,10]` at phase 49; `[0,8,1]` at phase 50; `[13,8,9]`, `[13,8,13]`, `[13,17,1]`, 和 `[13,17,5]` at phase 52; 和 `[12,18]` at phase 53. At other phases it returns true. Its cap theorem is a direct composition of the existing seven exclusion consumers.

The relation is exactly:

```lean
def refinedEdgeTable (s : Nat) :=
  (retainedEdgeTable s).filter fun e =>
    keepPrefixB s e.1 && keepPrefixB (s + 1) e.2.2
```

For the actual tuple `(Q,c,Z)`, the retained-edge theorem supplies membership with `Q` from row `b+s`, `Z` from row `b+s+1`, 和 `c` equal to that source row’s actual `JointChargeSupport.highCarry`. The source 和 target exclusion theorems discharge the two filter conditions. The elementary identity `profileWidth (s+1) = profileWidth s - advance s` aligns the target prefix, including the moving crops at phases 48 和 52. Flat membership keeps `Q ++ [c] ++ Z` unchanged.

The Boolean module reuses `edgeTupleMatchesB`, `AssignmentAgrees`, `InwardAssignmentAgrees`, 和 the original coordinate functions. Coefficients remain `X[t][j] = 23*t+j`; the explicit inward carry remains `H[t][k] = 22320+24*t+k`. The all-rows consumer visits all 240 original row indices 和 selects exactly 24 temporal edges. Modulo-80 table selection does not identify the three laps or their carries.

## Accounting, application control, 和 limits

This group adds no finite transition classification. Its six endpoints compose the retained relation 和 exclusions described in [W20PrefixWindowEdges.md](W20PrefixWindowEdges.md) 和 [W20SavedFiveCuts.md](W20SavedFiveCuts.md). The full publication group contains **10 modules / 40 endpoints**: Edges 2/5, Cuts 6/29, Refined 2/6.

The disposable A/B application compares the same final6c6 snapshots, containing 193930 和 182826 values. One arm applies the 15 coefficient-value pairs; the other filters complete source/carry/target tuples by the seven exclusions. Both preserve the existing physical 和 table propagators. This report asserts no A/B pruning count; measurements belong to their exact source-bound execution receipt.

The formal Boolean target is semantic satisfaction under explicit assignment contracts. It is not a proof of CNF serialization, propagation completeness, or implementation correctness. The construction remains a necessary restriction on accepted caps; it supplies no cap witness or P196 decision. Full arguments 和 provenance are in the [f549 refined README](https://github.com/taco-jpg/p196-algorithm/blob/f5491f159cfafe07bedd44e046d52f7e4b4c6383/research/checkpoints/494839-w20-temporal-cuts/refined/README.md).

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
