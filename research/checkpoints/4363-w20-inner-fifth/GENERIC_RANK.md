# Generic deletion-rank reuse

Status: the canonical support module has passed Lean 4.19.0 compilation, fresh official kernel replay, 和 endpoint axiom audit. The actual Fin240 consumer 和 full finite certificate remain separate.

Canonical source: 73c2db21d61428176b4a497601b05394e5972325, lean/P196/DeletionRank.lean.
Canonical SHA256: 699946776379b9d0e3a0313bbf1e18a3873ed0952c62c01f9214c99541e8f813.
Receipt: 1d8e751efe8ebbfd021501336e46572fdeb8efcc, reports/research/W20ScalarT240FifthSupport/verification.json.
Gate: 51554680050 / job 159334881556. Four builds, four fresh replays, five endpoint audits, errors[].

The endpoint P196.DeletionRank.rank_zero_of_bidirectional_decrease has only propext 和 Quot.sound. This author independently read the source 和 receipt. The preserved 49-line DeletionRank.lean differs from the canonical source only in a stale draft-status block-comment line; all declarations 和 proof terms are identical.

The proof is extracted from the existing U5Interface.ThirdColumn.three_columns_core strong induction. It uses arbitrary next/prev with next(prev t)=t, rank: T→Nat, 和 outgoing/incoming removal flags. Each indicated direction requires the destination rank to remain positive 和 strictly decrease. It assumes no fixed 124-phase domain, no U5 table, 和 no 12-row equality.

The Fifth support gate also checks fifthStep_mem_successors 和 fifthStep_mod12 (only propext/Quot.sound), plus two concrete 19-value rank probes with no axioms. SUPPORT_VERIFICATION.json records the exact four source hashes 和 accepted replay keys. It does not certify the complete Fifth table.

Actual consumer source: 8395be548010115108631403f9ab338fdf117afa, FifthRankConsumer.lean in this directory. It uses true next/prev on Fin240, actual entry positivity at both endpoints, separate rank-zero/full-code membership certificates, 和 symbolic projection afterward. Its independent semantic review is 46055bfb09aba9a8d72f76a382f204a841144571/research/checkpoints/4363-reviews/FifthRankConsumer-8395be54.json. Compilation remains root-owned 和 pending.
