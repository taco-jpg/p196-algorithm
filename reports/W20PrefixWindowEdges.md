# Actual temporal prefix tuples

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 206313a85d4767fc65b4a8ffddc606aaa9f228fc. P196 remains unresolved.

## Formal scope

This group has **2 modules / 5 public endpoints**. It establishes necessary temporal tuple membership for the original `W20ScalarT240.capsB` predicate, then binds those tuples to the original width-23 coefficient 和 inward-carry coordinates. It supplies no cap witness or P196 decision.

| Canonical Lean file | Public endpoints |
| --- | --- |
| `lean/P196/W20ScalarT240/PrefixWindowEdges.lean` | `PrefixWindow45.retained_edge_mem_of_partial`, `caps_retained_edge_mem`, `caps_retained_flat_mem` |
| `lean/P196/W20ScalarT240/PrefixWindowEdgeTable.lean` | `PrefixWindowTable.caps_edge_tableB`, `caps_all_edge_tablesB` |

Namespaces in this table are under `W20ScalarT240`. The cap-level tuple theorem assumes `4 ≤ width`, the original accepted cap, an actual offset `b ∈ {0,80,160}`, 和 `45 ≤ s ≤ 52`. The three laps keep independent original rows.

## Tuple 和 argument

`retainedEdgeTable s` selects a source `Q ∈ forwardDomain s`, a carry `c ∈ List.range 2`, 和 the target produced by the original `partialEdgeB`, requiring that target to belong to `forwardDomain (s+1)`. The cap theorem uses exactly:

```lean
Q := (rows.getD (b+s) []).take (profileWidth s)
c := JointChargeSupport.highCarry (b+s) (rows.getD (b+s) []) (profileWidth s)
Z := (rows.getD (b+s+1) []).take (profileWidth s - advance s)
```

The existing `highCarry t row k` is `(norm (row.drop k).reverse (scalarCarry t)).2`. Thus the source, target, 和 suffix carry come from the same physical edge. Existing actual-prefix necessity supplies acceptance; Forward supplies both domain memberships. The width identity aligns the target crop with its next profile:

| Source phase | Source length | Target length |
| --- | ---: | ---: |
| 45–47 | 4 | 4 |
| 48 | 4 | 3 |
| 49–51 | 3 | 3 |
| 52 | 3 | 2 |

`flattenRetainedEdge` preserves the order `Q ++ [c] ++ Z`. The Boolean consumer retains `AssignmentAgrees` 和 `InwardAssignmentAgrees`, with `X[t][j] = 23*t+j` 和 `H[t][k] = 22320+24*t+k`. It checks 24 actual edges: sources 45–52, 125–132, 和 205–212. Reduction modulo 80 chooses a table, never identifies actual variables or rows.

## Accounting 和 limits

This group reuses the existing Forward tables 和 physical prefix theorem; it introduces no new finite transition census. The complete publication group contains **10 modules / 40 endpoints**: Edges 2/5, Cuts 6/29, Refined 2/6. Endpoint counts include support lemmas, not distinct research discoveries.

The earlier [6c6b931e fixed-snapshot control](https://github.com/taco-jpg/p196-algorithm/tree/6c6b931eeda04d97c9195586ec882d576fb1cd01/research/checkpoints/494839-forward-edge-control) removed 27 values from 15 variables in each of two frozen snapshots, producing three carry singletons. Totals changed from 193957 to 193930 和 from 182853 to 182826. These are mask-dependent computational measurements; they do not make every removed value an unconditional cap exclusion. This report asserts no later A/B control result.

The Boolean statements prove semantic satisfaction under explicit assignment contracts. They do not certify a CNF serializer, an exporter, or a GAC implementation. Full source arguments 和 provenance are in the [f549 temporal README](https://github.com/taco-jpg/p196-algorithm/blob/f5491f159cfafe07bedd44e046d52f7e4b4c6383/research/checkpoints/494839-w20-temporal-cuts/temporal/README.md).

<!-- w20-window-reconciliation:start -->

## Canonical reconciliation

Verification: LEAN-VERIFIED for the registered endpoints of this group. The accepted source cohort is `206313a85d4767fc65b4a8ffddc606aaa9f228fc`; its receipt and source manifest remain unchanged. Canonical reconciliation source `2769d8645037f2d0a459ef804a2adb72b68ef66d` against main `679f0fd3b83168d6055bae55d3933a1ebafd38e7` passed 21 selected builds, 78 endpoint audits, and official replay or exact accepted-key reuse for all 21 modules. This is a selected-module reconciliation; P196 remains unresolved.

[Canonical receipt](research/W20WindowReconciliation/verification.json) · [Source manifest](research/W20WindowReconciliation/source_manifest.json) · [Accepted cohorts](research/W20WindowReconciliation/cohorts.json) · [Cache binding](research/W20WindowReconciliation/cache-binding.json)

<!-- w20-window-reconciliation:end -->
