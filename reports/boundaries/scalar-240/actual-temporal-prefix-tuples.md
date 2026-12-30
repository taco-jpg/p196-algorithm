# Actual temporal prefix tuples

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 206313a85d4767fc65b4a8ffddc606aaa9f228fc. P196 remains unresolved.

## Formal scope

This group has **2 modules / 5 public endpoints**. It establishes necessary temporal tuple membership for the original `W20ScalarT240.capsB` predicate, then binds those tuples to the original width-23 coefficient and inward-carry coordinates. It supplies no cap witness or P196 decision.

| Canonical Lean file | Public endpoints |
| --- | --- |
| `lean/P196/ScalarCapChecks240/PrefixWindowEdges.lean` | `PrefixWindow45.retained_edge_mem_of_partial`, `caps_retained_edge_mem`, `caps_retained_flat_mem` |
| `lean/P196/ScalarCapChecks240/PrefixWindowEdgeTable.lean` | `PrefixWindowTable.caps_edge_tableB`, `caps_all_edge_tablesB` |

Namespaces in this table are under `W20ScalarT240`. The cap-level tuple theorem assumes `4 ≤ width`, the original accepted cap, an actual offset `b ∈ {0,80,160}`, and `45 ≤ s ≤ 52`. The three laps keep independent original rows.

## Tuple and argument

`retainedEdgeTable s` selects a source `Q ∈ forwardDomain s`, a carry `c ∈ List.range 2`, and the target produced by the original `partialEdgeB`, requiring that target to belong to `forwardDomain (s+1)`. The cap theorem uses exactly:

```lean
Q := (rows.getD (b+s) []).take (profileWidth s)
c := JointChargeSupport.highCarry (b+s) (rows.getD (b+s) []) (profileWidth s)
Z := (rows.getD (b+s+1) []).take (profileWidth s - advance s)
```

The existing `highCarry t row k` is `(norm (row.drop k).reverse (scalarCarry t)).2`. Thus the source, target, and suffix carry come from the same physical edge. Existing actual-prefix necessity supplies acceptance; Forward supplies both domain memberships. The width identity aligns the target crop with its next profile:

| Source phase | Source length | Target length |
| --- | ---: | ---: |
| 45–47 | 4 | 4 |
| 48 | 4 | 3 |
| 49–51 | 3 | 3 |
| 52 | 3 | 2 |

`flattenRetainedEdge` preserves the order `Q ++ [c] ++ Z`. The Boolean consumer retains `AssignmentAgrees` and `InwardAssignmentAgrees`, with `X[t][j] = 23*t+j` and `H[t][k] = 22320+24*t+k`. It checks 24 actual edges: sources 45–52, 125–132, and 205–212. Reduction modulo 80 chooses a table, never identifies actual variables or rows.

## Accounting and limits

This group reuses the existing Forward tables and physical prefix theorem; it introduces no new finite transition census. The complete publication group contains **10 modules / 40 endpoints**: Edges 2/5, Cuts 6/29, Refined 2/6. Endpoint counts include support lemmas, not distinct research discoveries.

The earlier [6c6b931e fixed-snapshot control](https://github.com/taco-jpg/p196-algorithm/tree/6c6b931eeda04d97c9195586ec882d576fb1cd01/research/checkpoints/494839-forward-edge-control) removed 27 values from 15 variables in each of two frozen snapshots, producing three carry singletons. Totals changed from 193957 to 193930 and from 182853 to 182826. These are mask-dependent computational measurements; they do not make every removed value an unconditional cap exclusion. This report asserts no later A/B control result.

The Boolean statements prove semantic satisfaction under explicit assignment contracts. They do not certify a CNF serializer, an exporter, or a GAC implementation. Full source arguments and provenance are in the [f549 temporal README](https://github.com/taco-jpg/p196-algorithm/blob/f5491f159cfafe07bedd44e046d52f7e4b4c6383/research/checkpoints/494839-w20-temporal-cuts/temporal/README.md).

<!-- w20-predecessor-integration:start -->

## Canonical predecessor integration

Verification: source `a7842ebfc74bd383b390c66d07fd2092c1526cfc` against main `f53d96cfc8711d27bf2c3088667bcd0af26a66ed` passed the unchanged canonical gate for 50 selected modules, 19 groups and 133 endpoints. 40 modules reused exact previously accepted object keys; 10 received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Source manifest](../../research/W20PredecessorIntegration/source_manifest.json) · [Actual cache binding](../../research/W20PredecessorIntegration/cache-binding.json)

<!-- w20-predecessor-integration:end -->

<!-- accepted50-publication:start -->

## Original accepted50 evidence and metadata recovery

The original source a7842ebfc74bd383b390c66d07fd2092c1526cfc passed the unchanged canonical mathematical gate for 50 modules, 19 groups, and 133 endpoints, with 40 prior accepted-key reuses and 10 first official replays. Its resource gate also passed. Original run 51635424665 remains a whole-run failure because the later Ports checkpoint report-path audit failed. This separate publication-only maintenance is passed. No Lean compilation, kernel replay, or verifier run is repeated here.

The report's canonical integration text was regenerated with the exact original report formatter and authenticated raw receipts, because the original artifact did not include the generated Markdown reports. All original proof, resource, archive, and serialized-ledger bytes are preserved separately. The full87 closure keeps its original pre-acceptance partial-artifact label. No cap witness or P196 resolution is asserted.

[Original canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Original resources](../../research/W20PredecessorIntegration/resource-monitor.json) · [Publication recovery](../../research/W20Accepted50Publication/publication.json)

<!-- accepted50-publication:end -->
