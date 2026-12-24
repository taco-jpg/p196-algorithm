# Continuation2 narrow control review

**PASS — STATIC_TWO_PRIOR_RUN_DELTA_REVIEW. Reviewer native executions:0.**

Packet: `/tmp/r58_retry_recovery/hosted_continuation2`.

Runner:63224 bytes; SHA256 `d0e382949cfa64d900659616127bbdcc118db1a29f32b0e0ec25d0a9eee9b96a`.

Pins:100794 bytes; SHA256 `70983d3b454958afce51e5725c44536bb714c7764fff85608048c18cac211795`.

Workflow template:1851 bytes; SHA256 `8fc931c7273608e4cea1624e58fe41f3e07063e23fd6c105a60cc8a8a172ff9b`.

## Actual second-failure binding

The independent `/tmp/r58_retry_recovery/failure2_binding_review.json` is3586 bytes, SHA256 `db7ab20e7297630848b6c32371301ecce5eab272807821bb0710aa0234db2c38`. It binds the1168242-byte ZIP `0d5ed764768484122423991550fd3f14c7a32e5922c4b94ceca1ee968c0a6f47` to run51658421123/attempt1, source commit `416b6cc9040f2eb68c18fd8afb6a3095325df3b6`.

Actual master receipt: `ea0265ca4fc70071d68db86f1568cf06e1e916faf9bf5444ac7efd127f5d5591`. Actual compile log: `ce62683bdd3e0528f499705e9c62b12b98ef735eeee71e53c7280c5fbe11cbef`. Failed source: `1beb657ddda8deb67d983f9e21aaef09e5623a598886272deee632587db92d0d`.

The second run contains exactly runtime identity plus one strict-compilation process. Identity succeeds; compilation exits1 with a reaped child, no timeout, 和 no control/cleanup error. New completed modules:0. New objects:0. New replay/audit:0. Master 和 separate failure receipts agree. The original two accepted modules/12 endpoints still derive exclusively from nested original ZIP `bf6cb0862c38738796fd09a8afa6da4a864f3f997dc32b352f4897a7891d6bcb`.

## New control delta

`validate_failed_continuation` checks the exact second ZIP, original runner/pins/master/module receipts, source bytes, failed compile log, zero acceptance, 和 absence of emitted target objects. It requires the next fourth-source digest to differ from the actual failed digest. It also requires unchanged128 dependency records, runtime/limits, first-attempt provenance, 和 the two unstarted fifth-source rows. Those equality checks were independently checked against the recovered actual second-run pins.

`release_and_dedup` permits exactly the prior-run set `{51655714232, 51658421123}`. Both must remain terminal failures at attempt1 with their exact commits. Artifacts17797025919 和17797956114 must match their respective pinned sizes/digests/run identities. Any missing/extra prior run, oversized history, or current automatic rerun holds. The second failure authorizes the reviewed retry; it does not provide additional accepted objects.

The original accepted-prefix loader remains the sole source of the two reused pairs. The context remains130 accepted objects before new compilation, with exactly three remaining targets/16 endpoints. AST comparison confirms `run_native` is unchanged from d97e, whose native process code matched executed e861. The delta introduces no new native method, verifier, or mathematical acceptance shortcut.

## Frozen source 和 review references

Fourth source: `3549f0b2c3db805578d3ccefc8bbef0609502b7ef4771fd0a55c2291f29925d4`.

Fifth predicate/extractor: `7fe7ecb4c5f68d0968ea366be67a9ac464bebddbe9e33de8b09eb3c3b7d80d66`.

Fifth literal: `dcae43783c305e2c746e6b875350d4b222e70fa8357347773bd9e31282c97465`.

Released metadata records existing second-failure review https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045011605 . Original-prefix review8044611775 remains unchanged. This review adds no manager-approval condition.

All present prepared files match their hashes. The35 unchanged archive pieces remain absent locally by design, with their exact Git-blob/SHA256 pins retained. Actual hosted reconstruction/input checks still precede native work; no additional local archive download was required.

The saved evidence-check receipt `/tmp/r58_retry_recovery/continuation2_evidence_checks/receipt.json` has SHA256 `30aea8da29afceca7051148fd1a8ba5ca5c30aabce0593a419dcdf225644b786` 和 status `EXACT_TWO_PRIOR_ATTEMPTS_EVIDENCE_CHECKED_NO_NATIVE`. Its native/compile/replay/audit counters are0. This records evidence inspection, not a new Lean acceptance or a replacement for the previously lost full-preflight receipt.

**Result:** no concrete blocker found in the requested allowance/metadata delta. The remaining three sources still require actual strict compilation, same-object replay, 和 imported endpoint audits.
