# W20 T240 sparse Fifth support

Status: LEAN-VERIFIED for the five registered support endpoints by [the exact changed-source receipt](research/W20ScalarT240FifthSupport/verification.json) at `21402bdbf1ab72240f3431bc9163489790b10709`. It selects four modules against base `cfa00c67e5e1b5a1f9fb4f27080346676916f114`; this is not full-graph certification or a full-repository build. [The original 73c2db21 receipt](research/W20ScalarT240FifthSupport/original-73c2db21-verification.json) retains its earlier source universe. [Current union verification](../docs/VERIFICATION.md#current-active-verification) is separate.

| Registered support | Exact active source | Boundary |
| --- | --- | --- |
| `P196.DeletionRank.rank_zero_of_bidirectional_decrease` | [DeletionRank.lean](../lean/P196/DeletionRank.lean) | Actual-path rank implication under both directional inequalities 和 `next (prev t) = t`. |
| `W20ScalarT240.fifthStep_mem_successors`, `fifthStep_mod12` | [FifthSuccessors.lean](../lean/P196/W20ScalarT240/FifthSuccessors.lean) | Necessary sparse successor membership 和 arithmetic-clock reduction, with no realizability converse or row identification. |
| `W20ScalarT240.rankProbeMoving`, `rankProbeStationary` | [FifthRankProbe.lean](../lean/P196/W20ScalarT240/FifthRankProbe.lean) | `fifthNodeOK` for all 19 slots in each of two literal rows: phase 0/code `19*1448+w`, phase 2/code `19*1985+w`. |

[The registry](../lean/registry.d/W20ScalarT240FifthSupport.json) records those five endpoints. [FifthRankData.lean](../lean/P196/W20ScalarT240/FifthRankData.lean) contains the 561 literal packed rows 和 definitions; it supplies no all-row check by itself.

Evidence: the [canonical source-bound report](research/W20ScalarT240FifthSupport/verification.json), [earlier isolated report](research/W20ScalarT240FifthSupport/original-73c2db21-verification.json), and [failed local probe record](../research/checkpoints/4363-t240-fifth/RankProbe-local-failed.json) retain their separate outcomes. The [current verification record](../docs/VERIFICATION.md) identifies how these exact sources relate to the current union.

The generic P196.DeletionRank.rank_zero_of_bidirectional_decrease abstracts the existing U5Interface.ThirdColumn positive-rank proof. It requires a right inverse for next and actual edge inequalities in both directions; it does not assume a finite period or repeat any U5 table proof.

fifthStep_mem_successors retains the original physical witness and proves membership in a sparse necessary successor list. The stationary branch uses the actual normalized output residue in0..9; no converse realizability claim is required. fifthStep_mod12 reduces only the arithmetic clock.

FifthRankData preserves the exact561 packed rows from checkpoint98bc2b7ddf989148d9054460690fa173a651df77. Each coefficient w occupies five bits: 2*(rank+1)+outgoing. Entry0 means outside the seed; rank-zero alone does not imply entry positivity. Every actual consumer must establish positive entries at BOTH ends before using fifthRankEdgeOK, and must use a separate literal projection fact after rank-zero. The [independent source-boundary review](https://github.com/taco-jpg/p196-algorithm/blob/3aefd16039e8e82504cfad04343eba0770579ce2/research/checkpoints/4363-w20-inner-fifth/SPARSE_RANK_BOUNDARY_REVIEW_98bc.json) preserves the exact earlier successor/data blobs 和 consumer obligations. `fifthRankEdgeOK` returns true immediately for a target with entry zero; the two probes therefore do not establish target membership. The actual consumer must also instantiate the original 239-to-0 previous/next relation, prove every required finite lookup, 和 connect rank zero to the advertised surviving projection.

The two probe statements are representative finite certificate checks, not separate research results or full-graph certification. Their prior local run ended-9 after306.340517673s,peak583912KiB,empty stdout/stderr; cause was not reported. [That failed local receipt](../research/checkpoints/4363-t240-fifth/RankProbe-local-failed.json) is retained with its original source hash; the empty diagnostics do not establish OOM or kernel rejection. The original isolated canonical gate preserves the 8 GiB/1200 s limits 和 unchanged official replay/standard-axiom policy.

[FourthDomains](W20ScalarT240FourthDomains.md) now proves that actual width-at-least-4 caps lie in the 561 final fourth-domain states 和 130 projected phase pairs. That completed input-domain necessity does not itself prove positive packed Fifth entries at both ends or the remaining full-consumer obligations above.

Full computational graph counts10659→2067, Fourth projection561→469, pairs130→120 remain COMPUTED ONLY until the entire finite certificate and actual240-row consumer pass. No production cut, accepted cap, or P196 verdict is asserted.
