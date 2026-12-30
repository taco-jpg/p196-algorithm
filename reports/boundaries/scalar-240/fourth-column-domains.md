# W20/T240 checked fourth-column domains

Status: LEAN-VERIFIED for the registered finite-domain and actual-cap necessity theorems by [the exact changed-source receipt](../../research/W20ScalarT240FourthDomains/verification.json). External software controls remain separate.

Every original `capsB width rows = true` with `4 <= width` retains the actual code `361*x + 19*z + y` in the final phase domain for every `t < 240`. Eight necessary incoming/outgoing rounds use the complete saved stages, whose sizes are 2698→1605→884→641→578→573→566→562→561. The final domains contain 561 phase-labelled triples; their projection contains 130 phase-labelled pair states instead of 142, with twelve explicit removals. These are sums across the twelve phase domains, not counts of distinct unlabelled codes. Only the arithmetic clock uses modulo 12; no cap rows are identified.

## Canonical proof map

| Registered scope | Active Lean source |
| --- | --- |
| The exact nine stage/data definitions | [FourthData.lean](../../../lean/P196/ScalarCapChecks240/FourthData.lean) |
| Eight pruning equalities for each of twelve phases | [FourthCertificates](../../../lean/P196/ScalarCapChecks240/FourthCertificates/) |
| Initial-domain equality, all 96 pruning equalities, final count 561, exact projected/removed tables and counts 130/12 | [FourthFinite.lean](../../../lean/P196/ScalarCapChecks240/FourthFinite.lean) |
| `fourthStep_mod12`, `fourth_closed_domains`, `caps_fourth_domains` and `caps_fourth_projected_pairs` | [FourthGraph.lean](../../../lean/P196/ScalarCapChecks240/FourthGraph.lean) |

The [registry](../../../lean/registry.d/W20ScalarT240FourthDomains.json) records 15 modules and 23 endpoints. The receipt at `ce08abdc8fb38df160bf546bd282d8dcaf24864a` selects those 15 modules against base `56820e91df06aeb21b2b03c57011c094828f2862`, with 15 accepted unchanged replay keys, zero fresh replays and all 23 endpoint audits passed. [The earlier cf919770 receipt](../../research/W20ScalarT240FourthDomains/original-cf919770-verification.json) retains the 15 fresh official replays; its outer job subsequently failed during export parsing. This is changed-source verification. [Current whole-tree verification](../../../docs/VERIFICATION.md#current-active-verification) records the complete composed coverage separately.

The actual low carry, width-4 exterior predecessor and every true 239-to-0 transition remain explicit. The theorem retains all 240 actual row values. Necessary finite-domain membership neither constructs a cap nor proves that every surviving graph path is physically realizable. No derived cut, cap witness or P196 verdict is claimed.

## Data correspondence and remaining computation

[The complete three-line export](../../research/W20ScalarT240FourthDomains/fourth-export.txt) contains exactly the active `fourthStages`, `fourthProjectedTable` and `fourthRemovedTable` literal arrays. The [saved graph](../../../research/checkpoints/4363-t240-fourth/fourth-graph.json) and [projected-pair record](../../../research/checkpoints/4363-t240-fourth/fourth-projected-pairs.json) retain the matching arrays. Intermediate stage sizes and per-phase sizes are direct summaries of these literal data; only the final 561/130/12 totals have dedicated registered count theorems. The saved 4357/970 edge totals, 905388 external software controls, generator equivalence and additional saved-cycle diagnostics remain computational provenance, without a separate Lean certificate here.

Physical foundation `67b26a2f/7ecde822` passed two fresh official replays and four endpoint audits. Finite draft `1d2bf2fd` has SHA-256 `3a5912458eb3655f953c4e49bc91f07a1fdf908b5fefa1017ab23b0d4ffccac9`. Its graph, generator, inputs and 905388 software controls are preserved at that historical commit. Controls alone are not Lean verification.

Current proof map: [FourthFinite](../../../lean/P196/ScalarCapChecks240/FourthFinite.lean), the [twelve phase-certificate modules](../../../lean/P196/ScalarCapChecks240/FourthCertificates/), and [FourthGraph](../../../lean/P196/ScalarCapChecks240/FourthGraph.lean) are registered in [FourthDomains](../../../lean/registry.d/W20ScalarT240FourthDomains.json). The [completed canonical report](../../research/W20ScalarT240FourthDomains/verification.json) at source `ce08abdc8fb38df160bf546bd282d8dcaf24864a` records all four verification phases passed. The pending-verification sentences below preserve the earlier partitioned-source intake; they no longer describe this package's current gate status.

The [exact export](../../research/W20ScalarT240FourthDomains/fourth-export.txt), [earlier successful proof receipt](../../research/W20ScalarT240FourthDomains/original-cf919770-verification.json), [failed finite-gate receipt](../../research/W20ScalarT240FourthDomains/failed-46bd0fa9-receipt.json), [block partition](../../../research/checkpoints/4363-t240-fourth/block-partition.json), and [memory partition](../../../research/checkpoints/4363-t240-fourth/memory-partition.json) remain separate evidence. The [retained failure logs](../../research/W20ScalarT240FourthDomains/) preserve the failed build and export attempts rather than replacing them with the later successful outcome.

## Preserved failed stages

The first finite gate `51545730964` failed with explicit out-of-memory under the unchanged 8 GiB cap; [its original log](../../research/W20ScalarT240FourthDomains/failed-52673a84-job.log) and [memory-partition manifest](../../../research/checkpoints/4363-t240-fourth/memory-partition.json) remain. The nine definitions/tables and seven original public finite theorem statements were preserved while the 96 stage/phase checks were separated across twelve phase modules.

The first phase partition also failed; [its receipt](../../research/W20ScalarT240FourthDomains/failed-46bd0fa9-receipt.json), [job log](../../research/W20ScalarT240FourthDomains/failed-46bd0fa9-job.log) and [block-partition manifest](../../../research/checkpoints/4363-t240-fourth/block-partition.json) retain that attempt. Some phases then split filter inputs into 16-state blocks, recombining them with `List.filter_append` under the same predicate and original theorem statements.

[The later FourthGraph elaboration failure](../../research/W20ScalarT240FourthDomains/failed-834e8f8c-job.log) and [the export-parser failure after successful canonical verification](../../research/W20ScalarT240FourthDomains/failed-cf919770-export-job.log) are separate events. The saved `FourthGraph.lean.txt` differs from the active consumer at one proof line: `unfold fourthCode pairCode` became `dsimp only [fourthCode,pairCode]`. Its four public statements are unchanged. Earlier pending labels in the saved manifests describe those historical stages; the current source-bound receipt above supersedes them for the active registered modules.
