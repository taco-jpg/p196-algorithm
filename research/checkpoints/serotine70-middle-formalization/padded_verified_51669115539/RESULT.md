# Verified same-history padded middle joins

The declarations `P196Research70.BMiddlePaddedValue.padded_digit_join`, `padded_value_join`, 和 `actual_B_padded_middle_contract` are VERIFIED. P196 remains unresolved.

For k=m+4 和 full width L=2k+c, the SAME supplied `MiddleHistory` retains the actual canonical predecessor at time t-1, zero full carry, 和 both zero middle-boundary carries. The first helper identifies each actual current middle digit with the zero-inlet output of the restricted original coefficient block. The second proves that the current fixed-width middle value equals the predecessor middle value plus its fixed-width reflected value. Both helpers retain the original current canonical representation 和 t>0; they add no positive-c hypothesis.

The final wrapper obtains one such history from researcher13's accepted B-shell contract under its original t>0,1≤c, canonical width 和 B11-prefix premises. It returns that SAME history with both consequences. The proof reuses the accepted generic interval transport, same_middle_input, value_congr 和 value_add.

Leading zeroes are allowed. No canonical-middle claim, ordinary reverse10 identity, closed multi-time middle orbit, or global B exclusion is asserted. Arbitrary-width EntryFrontier adaptation requires exact width transport 和 bounded canonical-predecessor equality under its existing integration ownership.

Actual run51669115539/job159716780822 at452c93ba8d55d3c7f9a48349b5cf155e06e552ec passed fresh strict Lean4.19 compilation, official replay of the SAME emitted object 和 separate imported #print axioms, all exits0. The first2 axiom lists are exactly propext/Quot.sound; the actual wrapper additionally uses Classical.choice. The unchanged source binds the intended statement; no extra expected-type example is claimed.

All82 accepted dependencies were reused, with identical before/after snapshots 和 zero dependency compilation/replay. Exactly3 native stages ran. The complete originalZIP retains all73 artifact files. Original researcher13 authorship/acceptance remain with13. Canonical whole-project integration remains separate.

## Exact actual receipt

{
  "attempt": "1",
  "dependency_compiles": 0,
  "dependency_replays": 0,
  "native": 3,
  "old_snapshot_same": true,
  "original_artifact_files": 73,
  "receipt_bytes": 156788,
  "receipt_sha256": "fa1f922023ba362dc5e2b160cc9f744a7507711afec31f2bcb15005378b3d770",
  "run": "51669115539",
  "source_commit": "452c93ba8d55d3c7f9a48349b5cf155e06e552ec",
  "status": "R70_PADDED_GATE_PASSED",
  "steps": [
    {
      "command": [
        "/home/runner/work/_temp/p196-r70-padded-work/runtime/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-DwarningAsError=true",
        "--root=/home/runner/work/_temp/p196-r70-padded-work/objects",
        "-o",
        "/home/runner/work/_temp/p196-r70-padded-work/objects/P196Research70/BMiddlePaddedValue.olean",
        "/home/runner/work/_temp/p196-r70-padded-work/objects/P196Research70/BMiddlePaddedValue.lean"
      ],
      "exit": 0,
      "label": "padded_00_P196Research70.BMiddlePaddedValue_compile",
      "log_sha256": "3ef14d3d01e23dcb0dd63a89fe7509404a50908d39578cb54b45b30826f0e660",
      "seconds": 0.6144765519999993
    },
    {
      "command": [
        "/home/runner/work/_temp/p196-r70-padded-work/runtime/lean4checker",
        "P196Research70.BMiddlePaddedValue"
      ],
      "exit": 0,
      "label": "padded_00_P196Research70.BMiddlePaddedValue_replay",
      "log_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
      "seconds": 0.3696368800000016
    },
    {
      "command": [
        "/home/runner/work/_temp/p196-r70-padded-work/runtime/lean-4.19.0-linux/bin/lean",
        "-j1",
        "-DwarningAsError=true",
        "--root=/home/runner/work/_temp/p196-r70-padded-work/imported_audits",
        "/home/runner/work/_temp/p196-r70-padded-work/imported_audits/P196Research70_BMiddlePaddedValueImportedAudit.lean"
      ],
      "exit": 0,
      "label": "padded_00_P196Research70.BMiddlePaddedValue_imported_audit",
      "log_sha256": "3ef14d3d01e23dcb0dd63a89fe7509404a50908d39578cb54b45b30826f0e660",
      "seconds": 0.36634169100000236
    }
  ],
  "target": [
    {
      "axioms": {
        "P196Research70.BMiddlePaddedValue.actual_B_padded_middle_contract": [
          "propext",
          "Classical.choice",
          "Quot.sound"
        ],
        "P196Research70.BMiddlePaddedValue.padded_digit_join": [
          "propext",
          "Quot.sound"
        ],
        "P196Research70.BMiddlePaddedValue.padded_value_join": [
          "propext",
          "Quot.sound"
        ]
      },
      "compile_mode": "fresh_compile",
      "compile_status": "FRESH_COMPILE_PASSED",
      "module": "P196Research70.BMiddlePaddedValue",
      "new_mathematical_credit": true,
      "object_sha256_after_audit": "2320239de62650759d225ec81fa111647a4460b0d9e9a9a1a29d46fad4ddf43b",
      "object_sha256_after_replay": "2320239de62650759d225ec81fa111647a4460b0d9e9a9a1a29d46fad4ddf43b",
      "object_sha256_before_replay": "2320239de62650759d225ec81fa111647a4460b0d9e9a9a1a29d46fad4ddf43b",
      "same_object": true,
      "source_sha256": "7aff81f7c92148b22a8b2dcfa69959b216821aeafdd8cafd45e74ccb7af74fd0",
      "status": "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED"
    }
  ],
  "zip_sha256": "ba174729466ae202e0bd22df5b27bbd190bad02691df62a877655f17f97d7bc2"
}
