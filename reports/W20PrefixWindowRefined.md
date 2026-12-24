# Temporal tuples filtered by the seven prefix exclusions

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 206313a85d4767fc65b4a8ffddc606aaa9f228fc. P196 remains unresolved.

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

<!-- w20-window-reconciliation:start -->

## Canonical reconciliation

Verification: LEAN-VERIFIED for the registered endpoints of this group. The accepted source cohort is `206313a85d4767fc65b4a8ffddc606aaa9f228fc`; its receipt and source manifest remain unchanged. Canonical reconciliation source `2769d8645037f2d0a459ef804a2adb72b68ef66d` against main `679f0fd3b83168d6055bae55d3933a1ebafd38e7` passed 21 selected builds, 78 endpoint audits, and official replay or exact accepted-key reuse for all 21 modules. This is a selected-module reconciliation; P196 remains unresolved.

[Canonical receipt](research/W20WindowReconciliation/verification.json) · [Source manifest](research/W20WindowReconciliation/source_manifest.json) · [Accepted cohorts](research/W20WindowReconciliation/cohorts.json) · [Cache binding](research/W20WindowReconciliation/cache-binding.json)

<!-- w20-window-reconciliation:end -->
