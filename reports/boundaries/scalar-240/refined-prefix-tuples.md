# Temporal tuples filtered by the seven prefix exclusions

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source 206313a85d4767fc65b4a8ffddc606aaa9f228fc. P196 remains unresolved.

## Formal scope

This group has **2 modules / 6 public endpoints**. It composes the original retained temporal relation with the seven actual prefix exclusions. It preserves the same source, carry, and target throughout; it neither enumerates new transitions nor changes the existing Forward tables.

| Canonical Lean file | Namespace and public endpoints |
| --- | --- |
| `lean/P196/ScalarCapChecks240/PrefixWindowRefined.lean` | `W20ScalarT240.PrefixWindowRefined`: `caps_keep_prefixB`, `refined_edge_mem_of_retained`, `caps_refined_edge_mem`, `caps_refined_flat_mem` |
| `lean/P196/ScalarCapChecks240/PrefixWindowRefinedTable.lean` | `W20ScalarT240.PrefixWindowRefinedTable`: `caps_refined_tableB`, `caps_all_refined_tablesB` |

The core cap consumers assume the original `capsB width rows = true`, independent offset `b ∈ {0,80,160}`, and source phase 45–52. Existing `caps_width_four` discharges the retained-edge width premise. The Boolean consumers specialize to width 23 with the original coefficient and inward-carry assignment contracts.

## Exact filter and proof

`keepPrefixB` rejects `[10,3,10]` at phase 49; `[0,8,1]` at phase 50; `[13,8,9]`, `[13,8,13]`, `[13,17,1]`, and `[13,17,5]` at phase 52; and `[12,18]` at phase 53. At other phases it returns true. Its cap theorem is a direct composition of the existing seven exclusion consumers.

The relation is exactly:

```lean
def refinedEdgeTable (s : Nat) :=
  (retainedEdgeTable s).filter fun e =>
    keepPrefixB s e.1 && keepPrefixB (s + 1) e.2.2
```

For the actual tuple `(Q,c,Z)`, the retained-edge theorem supplies membership with `Q` from row `b+s`, `Z` from row `b+s+1`, and `c` equal to that source row’s actual `JointChargeSupport.highCarry`. The source and target exclusion theorems discharge the two filter conditions. The elementary identity `profileWidth (s+1) = profileWidth s - advance s` aligns the target prefix, including the moving crops at phases 48 and 52. Flat membership keeps `Q ++ [c] ++ Z` unchanged.

The Boolean module reuses `edgeTupleMatchesB`, `AssignmentAgrees`, `InwardAssignmentAgrees`, and the original coordinate functions. Coefficients remain `X[t][j] = 23*t+j`; the explicit inward carry remains `H[t][k] = 22320+24*t+k`. The all-rows consumer visits all 240 original row indices and selects exactly 24 temporal edges. Modulo-80 table selection does not identify the three laps or their carries.

## Accounting, application control, and limits

This group adds no finite transition classification. Its six endpoints compose the retained relation and exclusions described in [W20PrefixWindowEdges.md](actual-temporal-prefix-tuples.md) and [W20SavedFiveCuts.md](seven-prefix-and-coefficient-cuts.md). The full publication group contains **10 modules / 40 endpoints**: Edges 2/5, Cuts 6/29, Refined 2/6.

The disposable A/B application compares the same final6c6 snapshots, containing 193930 and 182826 values. One arm applies the 15 coefficient-value pairs; the other filters complete source/carry/target tuples by the seven exclusions. Both preserve the existing physical and table propagators. This report asserts no A/B pruning count; measurements belong to their exact source-bound execution receipt.

The formal Boolean target is semantic satisfaction under explicit assignment contracts. It is not a proof of CNF serialization, propagation completeness, or implementation correctness. The construction remains a necessary restriction on accepted caps; it supplies no cap witness or P196 decision. Full arguments and provenance are in the [f549 refined README](https://github.com/taco-jpg/p196-algorithm/blob/f5491f159cfafe07bedd44e046d52f7e4b4c6383/research/checkpoints/494839-w20-temporal-cuts/refined/README.md).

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
