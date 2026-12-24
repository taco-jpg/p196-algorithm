# Independent audit of the W20 assembly control

Computational/source audit: PASS. This is not a Lean verification claim.

The original control script and its fixture/sample files were left unchanged.
The audit parsed the exact head and tile tables from pinned repository source
at `becb5246df580cdf1a108cacb4d5fcd212b1276e`, compared them to the fixture,
and replayed precisely the 1920 already saved accepted local edges. No new
samples, cap-cycle search, SAT query, or search-frontier change was made.

The independent Python replay uses integer polynomial evaluation and repeated
`divmod` for canonical decimal digits. This differs from the original JS
Horner evaluator and decimal-string conversion. It also recomputes both
original physical exits and the actual `P8UniversalPump.nextCore` marker.
Every sample agrees with both complete core and complete word targets.

For all 240 phases, a second finite audit checks actual exterior inlet,
overflow, preceding high digit, aligned exterior pairing, scalar-stock
normalization, stock-length update, and consumed next exterior cell.
Tile winding occurs at source phases 76, 156, and 236. At source phase239,
`cut % 20 = 0`, the preceding high digit is6, overflow is0, and winding is0;
the target is the true phase0 row.

At a zero cut index, `ports(t).p` correctly uses the normalization of the
entire reversed tile at its steady high carry. Replacing that carry lookup
by an unconditionally empty suffix would not implement the original index
formula. The control retains the correct modulo20 lookup.

The marker is the first digit of the normalized high cap when overflow is1;
it is not the outer final overflow digit1. `coreNext` follows the published
marker definition. The separate full-word check includes the actual final
overflow through canonical decimal conversion. The JS zero-value convention
is immaterial here: every complete template has positive integer value,
which the independent audit asserts for every sample.

Historical pre-gate correspondence (retained): Lean counterparts are the current separately owned AssemblyData/AssemblyStep
drafts: `exterior_facts_checked`, `stock_facts_checked`, and
`edge_normalized_pairing`. ScalarPairing provides the exact imported list
identities. Those sources require the parent-owned compilation/replay gate;
this audit does not replace it.

Current canonical counterparts: [AssemblyData.lean](../../../../lean/P196/W20ScalarT240/AssemblyData.lean), [AssemblyStep.lean](../../../../lean/P196/W20ScalarT240/AssemblyStep.lean) 和 [ScalarPairing.lean](../../../../lean/P196/W20ScalarT240/ScalarPairing.lean) are registered 和 verified. The [fresh gate](../../../../reports/research/W20Assembly/verification-fresh-e5c5b8d.json) covers five modules/43 endpoints; [AssemblySafety.lean](../../../../lean/P196/W20ScalarT240/AssemblySafety.lean) additionally proves conditional ordinary safety at reserve1. This computational audit remains separate from those proofs. Use the [saved-data replay instructions](../README.md#reproduce-only-the-saved-audit) 和 [wrapper](../replay_saved.py); the original script retains its historical absolute root while the wrapper retargets only an isolated copy.

`audit-receipt.json` records exact source Git blobs, input/output file digests,
coverage, and boundary rows. `frozen-source-values.json` preserves the values
extracted from the pinned source so the comparison can be repeated without
trusting the original fixture alone.
