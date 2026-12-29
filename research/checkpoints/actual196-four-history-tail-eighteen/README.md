# FourHistoryTailEighteenContinuation

**Status: THREEPASS.** The strict Lean 4.19 compilation, official same-object kernel replay, and expanded imported statement/axiom audit all passed. This is a new necessary sixth-column classification for one arm of the same actual four-row history. It neither proves nor disproves P196.

## Established result

The canonical endpoint concerns a single positive-seed orbit at times `t-3,t-2,t-1,t`, where `t >= 4`. The current O column-sum prefix is `[10,0,2,0,9]`, the actual Q-to-P step grows, and the actual Q coefficient at index four is eighteen. It retains `R=Q`, `Q+1=P`, `P+1=O`, all three exact normalized widths and complete maps, the accepted same-row Q/R carry profiles, and width lower bounds `R,Q>=7`, `P>=8`, `O>=9`.

The sixth coefficients and carries satisfy:

- Either `Q[5]=0`, `lowQ[6]=backQ[5]=0`, and `P[5]=9`;
- or `Q[5]=9`, `lowQ[6]=1`, `backQ[5]=backQ[6]`, and `P[5]=8+backQ[6]`, with this actual reflected carry bounded by one.

Whenever `P[5]=9`, `backP[6]=0`. The R alternatives remain coupled to the same Q coefficient:

| R prefix | Q[5] | R[5] | lowR[6] | backR[6] |
|---|---|---|---|---|
| `[9,0,9,10,8]` | 0 | 10 | 1 | 0 |
| `[9,0,9,10,8]` | 9 | 9 | 0 | 1 |
| `[9,0,9,10,8]` | 9 | 14 | 1 | 1 |
| `[9,0,14,9,18]` | 0 | 9 | 1 | 1 |
| `[9,0,14,9,18]` | 9 | 14 | 1 | 0 |

The theorem does not assert existence of a history realizing any row of the table. In particular, neither fifth-column R arm is excluded merely by this classification. The detailed symbolic equations and proof are in `MATHEMATICAL_NOTE.md` and the Lean source; no new inverse or rank enumeration was performed.

## Public Lean endpoints

Namespace: `P196.Direct196Nongrowth.FourHistoryTailEighteenContinuation`.

| Theorem | Arguments | Exact role |
|---|---:|---|
| `raw_tail_eighteen_sixth_profile` | 18 | The same admissible R/Q/P rows, their full maps and accepted correlated profiles, plus the P reflected carry supplied by O, imply `QPSixth` and `RSixth`. |
| `canonical_o100209_tail_eighteen_sixth_profile` | 20 | Instantiates the raw theorem on the four actual canonical orbit rows, preserving widths, maps and profiles. |

The audit supplies every argument and expands both new predicates, both imported correlated profiles, and the prefix lists. No theorem statement or audit byte changed during proof repair.

## Exact accepted artifacts

| Artifact | Bytes | Git blob | SHA-256 |
|---|---:|---|---|
| Lean source | 10,893 | `25e098b125fa561c1f91fa098fcbb0db57455d83` | `d91fe7024a611869d36ff7c1b7f045bb44be14273425079fed176847e079946a` |
| Compiled object | 2,609,712 | `d8d393995b40f16b97d18f89b0e5356a98f12fc3` | `b76a45bbf62e01f6015a709b83204933d31c9ba3e6c7e4c05c5871df90c0ef61` |
| Expanded audit | 8,342 | `b178cc3bd057b3f105ca431ff8f65bb16f303150` | `496883850cdb728ec45b1b7d366fea66ebd1dd7384fbb6e150e70836e10b44a5` |

`RESULT.json` is the complete accepted receipt. The sixteen dependency source/object pairs and their exact imports are pinned in `PLAN.json`; their objects were consumed through read-only symlinks. Every pair was checked before and after execution and remained unchanged. No accepted provider was recompiled or replayed. The compiler is pinned Lean 4.19.0, commit `6caaee842e94`, and the official checker is pinned to upstream `e11f65c651edd58d68ba260015d2bfde5102cd7f`.

| Accepted stage | Wall time | Outcome |
|---|---:|---|
| Strict compile (`compile4`) | 15.179 s | PASS |
| Official same-object replay | 8.898 s | PASS; object hash unchanged |
| Fully expanded imported audit | 1.990 s | PASS; object hash unchanged |

Both public endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proofs, custom axioms, native-decide certificates, or unverified imported dependencies. Execution limits were 8 GB address space and 1,200 seconds per file/stage, with one compiler thread. The highest recorded child RSS was 600,316 KiB.

## Failure preservation and recovery

`original/` preserves the first failed direct-omega source and the finite-bit-split source used for the two externally killed attempts. `logs/` and `FAILED.json` preserve those earlier attempt records. Only the private `scalar_qp` proof changed; the final proof follows the explicit `x<=8` versus `x>=9` mathematical argument. `REPAIR.json` records the proof-only changes.

The two SIGKILLs produced no Lean diagnostic; they are recorded as unknown external terminations, not mathematical counterexamples. `RESOURCE_EVENTS.json` preserves their exact measurements. After compilation and replay succeeded, filesystem exhaustion blocked writing the audit command receipt before any audit compiler started. The audit was therefore run once using `/tmp/p196-531-tail18-audit` for its small receipts. `audit-recovery/` contains the complete original audit evidence and recovery runner, and also preserves the truncated workspace result. The complete result was copied back without recompilation or replay; `ENOSPC_RECOVERY.json` records this repair.

The native commands actually executed, their working directories, environment, limits, and source hashes are recorded in the corresponding command JSON files. Historical runners and logs are evidence and should not be overwritten by a subsequent execution. `MANIFEST.json` binds the retained checkpoint artifacts. The accepted source/object hashes above are the authority for reusing this theorem.
