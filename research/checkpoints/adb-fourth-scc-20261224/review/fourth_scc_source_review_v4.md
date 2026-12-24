# Independent Count split source review — version 4

**Verdict: PASS source review; Lean gate pending.** Date: 2026-12-24. Reviewer: `/root/fourth_count_review`.

The separate six-module candidate preserves both count definitions 和 all seven public theorem headers byte-for-byte. Both symbolic algebra proofs are also byte-identical to the compiled repair01 source. The filter remains `fourthSupport a x w && recurrent a x w` over `List.range 19`; no premise or predicate is weakened.

## Exact reuse 和 arithmetic

All 36 unaffected pair bindings match the original private theorem module, name, statement, 和 literal value. All 17 unchanged row references match their original source statements. The two new pair statements remain `sccCountPair 4 9 = 5` 和 `sccCountPair 10 8 = 6`.

Every term of each changed row rewrites using its corresponding known value before literal arithmetic. Final assembly covers all 19 new rows 和 all 19 original rows. It proves `newTotal + 7 = oldTotal`, combines this with original `fourth_counts = 1005`, 和 cancels 7 through `Nat.add_right_cancel` to obtain 998. The candidate contains no `omega`, admission, new axiom declaration, unsafe declaration, or native-decide proof. No original accepted pair computation is repeated by this proof structure.

All six source hashes 和 sizes match manifest SHA256 `ade81fb43e4184af7291edbedf776d4ff7d417b74dd547ba21ea1fcf54cc51b7`. Execution order is topological: Algebra, Pair49, Pair108, Row4, Row10, final Count.

## Registry relocation

The draft registry contains 21 unique modules 和 the unchanged 24 endpoints. All seven Count endpoint mappings agree with their new defining modules; all other mappings, roots, scope, 和 metadata are unchanged. Registry SHA256: `0b8992cd4a9e518c54c757470354eea62efbeee17503a0a2b9c2fecc07f75df3`. This remains a draft, without canonical integration.

Both definitions move to `TransparentFourthSccCountAlgebra`:

| Endpoint suffix | Defining module |
|---|---|
| `scc_fourth_counts` | `TransparentFourthSccCount` |
| `unchanged_pair` | `TransparentFourthSccCountAlgebra` |
| `unchanged_row` | `TransparentFourthSccCountAlgebra` |
| `scc_pair108` | `TransparentFourthSccCountPair108` |
| `scc_pair49` | `TransparentFourthSccCountPair49` |
| `scc_row10` | `TransparentFourthSccCountRow10` |
| `scc_row4` | `TransparentFourthSccCountRow4` |

## Preserved failure evidence

Retained Count attempt02 source, object, logs, 和 receipts match the actual gate. Strict compilation returned 0 after 111.925377669 seconds. Official replay returned -9 after 53.293507359 seconds with an empty log. The failed declaration 和 cause remain unknown; an ImportedAudit source file does not establish an executed audit.

The retained object SHA256 is `c96b365f6459369f4a37fb8348922ef0fff3dab807a28c1c50d7a15dd78b45f8`. The active source 和 object were unchanged at review. Earlier review versions 和 failure evidence remain preserved.

## Acceptance boundary

The split 和 literal rewriting provide a plausible alternative proof structure. Static review establishes no runtime or replay-resource benefit. The parent-owned gate must establish compilation, source/object identity, axiom output, 和 official replay acceptance for all six modules. This reviewer launched no compiler, replay, graph query, or numerical search.

The mathematical scope remains a necessary 998-triple filter under the existing physical-cycle premises. It supplies no proof that every retained triple lies on a graph cycle. P196 remains undecided.
