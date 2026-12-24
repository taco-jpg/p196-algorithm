# Verified common time guard for the exact-width B frontier

## Actual acceptance

`P196Research70.BSharpFrontierTime.actual196_sharp_frontier_time` passed strict Lean 4.19.0 compilation, official kernel replay of the same emitted object, 和 a separate imported full-type 和 axiom audit.

- Original run: `51680131831`, attempt `1`.
- Original job: `159753287872`.
- Original source commit: `69184d2851cc80f7156a8ab2d0b390ecf2841e51`.
- Original artifact: `17806925843`; ZIP size `4352278` bytes; SHA256 `0ad42af8e4fc4f17b8836205fde0c89a9536cc9383e687b38598206ec3fc4ada`.
- Actual gate status: `R70_SHARP_FRONTIER_TIME_GATE_PASSED`.
- Raw gate receipt: SHA256 `c1d87ad9e1c2e190aa0d63472901aa2dc9d6be27c89e9e5e5fddee8553736ff7`, `162963` bytes.
- Unchanged source: SHA256 `d876b7783cfadbc86c93f9c98cb7e78911895f0c5c82c503f1e0ac9892531259`, `1154` bytes.
- Emitted object: SHA256 `40dac3aaa917615c1fa438124169abc0045e06d7a24cae94c759cd9d13dcc177`, `62864` bytes.
- Frozen full-type harness 和 actual exported generated audit: SHA256 `610ca078ff0914ce2343c96424636fadd143027e6d8d3720d40290832e105af7`, `686` bytes each; byte-identical.
- Actual printed axioms: `[propext, Classical.choice, Quot.sound]`.

## Mathematical statement 和 attribution

For natural numbers `t`, `m` 和 digits `d`, the original hypotheses are `110 <= t`, `Canonical (orbit 196 t) d (2*m+9)`, the exact B word prefix at `m+4`, full carry `1`, 和 `Palindrome (orbit 196 (t+1))`. The theorem concludes `113 <= t` 和 `t % 6 = 5`.

The proof imports only the already accepted `P196Research70.BDeltaOneClockResidue`. It obtains the phase from `actual196_delta_one_clock_mod_six` 和 uses arithmetic to close the time guard before any predecessor history is selected. The original Clock, researcher13, 和 established legacy proofs retain their original authorship 和 acceptance origins.

This is one conditional boundary theorem. It does not prove or disprove the global P196 conjecture 和 does not claim a whole-project canonical build.

## Verification boundary

Exactly three new native stages exited zero in order: compilation, same-object official replay, 和 imported full-type/axiom audit. All 85 accepted dependencies were reused. All 249 source/object/trace bindings were identical before 和 after the new proof. No accepted dependency was recompiled, replayed, or re-audited by a new native process.

The three older legacy recoveries belong to the original accepted Clock run. Its original namespace changed from 241 to 247 bindings through exactly six recorded recovery files; the new Time gate starts 和 finishes with all 249 bindings, including the accepted Clock source 和 object. Temporal retains its original source/object/trace provenance with zero repeated native stages.

The data-only independent audit passed all 1078 checks. It rehashed the complete original 90-member ZIP, all seven exported dependency source/object pairs 和 the Temporal trace, the emitted target object, actual logs, full-type harness, 和 exported generated audit. The original78 core raw objects 和 runtime binaries are not duplicated in this artifact; their exact original metadata, pinned tuples, 和 actual runtime/dependency rehash records are retained 和 checked.

## Honest audit history

The first data-only invocation was rejected because its `--jobs-json` argument mistakenly contained `37746516200e` instead of `37786516200e`. It had passed 1073 checks but had not established raw job identity. Its report, traceback, 和 inventory are preserved under `independent_audit_initial/` in this publication. Correcting only that invocation path 和 using a fresh output directory produced the 1078-check acceptance. The auditor, source, compiler object, native logs, 和 original artifact were unchanged. No new proof execution or download occurred.

## Preservation

The original ZIP preserves all 90 members. Selected raw files, both audit outcomes, the auditor, reviews, 和 complete member inventory are additionally exposed for convenient inspection. `MANIFEST.json` identifies every selected file by byte count, SHA256, 和 Git blob. Publication consists of immutable blobs only; the root formalizer owns commits, integration, 和 workflow retirement.
