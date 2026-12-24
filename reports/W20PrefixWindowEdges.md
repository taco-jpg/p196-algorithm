# Actual temporal prefix tuples

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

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

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
