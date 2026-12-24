# Exact235 / new25 launch 和 result interpretation

This is a documentation supplement to the frozen, unexecuted control package `fb78f7c7db22f3e7578154ca63f441b8cd47fe6c`. It changes no controller, source, registry, proof limit, or acceptance rule. Root owns the single workflow activation. This document is not an executed gate receipt.

## Immutable inputs

| Input | Binding |
|---|---|
| Controller | `reuse235_runner.py`, SHA256 `e039b05a13438662a131a970459dbde8d1fb7ccade10645a81d668c8f64f09c4` |
| Control manifest | SHA256 `df760b0f35684287be46cbe850f999fb6d74cee7bf62601c07852fb5051d54c5` |
| Prior accepted-object artifact | `17785722002`, 98142467 bytes, SHA256 `7ac8dfd9874b62bcf77d2a5cf23866f928a3710162938e1ab7e7e0b8f6bf21da` |
| Original prior proof evidence | Run `51628629922`, job `159582110685`, immutable archive `ae85b1c340fd7ba035ccb47732191c5747d953db` |
| New25 package | Commit `679848c4d689ab85ebf5981efc80ce6140fbf2d0`, directory `research/checkpoints/ffba-left-tail-verified52/new-targets25-20261224` |
| New25 manifest | SHA256 `90e4d7228882acf2aadb23e980d21578619d5928bcbac2fa6d269fd4e37e6d33` |
| New25 registry | SHA256 `d48313f8233023e49e2c9c603f2d7eb5b971da62f8bd6eff0e499b3611dba01c` |
| Strict builder | `build.py`, SHA256 `28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00` |

The235 accepted dependencies are the original224 pairs plus exactly11 individual PASS modules from the prior partially failed cohort. Their24 original endpoint audits, source snapshots, logs, receipts, 和 object hashes remain binding. Neither failed scalar object enters the accepted set. Reusing these235 pairs performs zero accepted compilations, zero accepted official replays, 和 receives zero new mathematical credit.

## Source-level launch contract

The workflow must acquire the pinned artifact 和 complete controller/new25 directories before invocation. A tooling-only export may provide the exact Lean/checker binaries; their hashes are rechecked by the controller. It does not provide new proof acceptance.

The work directory must be new 和 disjoint from the input directories. The new25 package preserves relative `source_text/... .lean.txt` paths.

```text
python3 reuse235_runner.py prepare --prior-artifact PRIOR235.zip --target-package FROZEN_NEW25_DIRECTORY --work NEW_EMPTY_DIRECTORY --lean EXACT_LEAN --checker EXACT_CHECKER
python3 reuse235_runner.py targets --work NEW_EMPTY_DIRECTORY --plan-sha256 SHA_PRINTED_BY_PREPARE
```

The second invocation must receive the actual plan SHA emitted by successful preparation. There is no restore mode 和 no supported same-directory resume. The workflow must preserve the whole work directory with an unconditional artifact-upload step, including when preparation, compilation, replay, auditing, or a later workflow step fails. Do not replace a missing receipt by a synthetic successful receipt.

The original limits remain1200 seconds wall/CPU,8GiB address space, 和 one Lean thread for each proof process. Only the25 pinned new sources receive fresh strict build, official same-object replay, 和 separate imported endpoint audits. The exact scope is25 modules/43 distinct endpoints/260 total source nodes.

The historic native75487 outcome remains UNKNOWN. Corrected `PhaseTwoNinePrefix85d3` 和 consumer550e are explicitly new targets requiring all three checks. They are not accepted from the old native run. The newest3287/bf18 pair is outside this package.

## Exact result meanings

| Observed record | Interpretation |
|---|---|
| `prepare_status.json: PREPARED_NO_PROOF_EXECUTION` plus `intake.json: EXACT235_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION` | The exact input graph and235 original source/object pairs passed intake. No new theorem was checked. |
| Target `PASSED` | That source passed strict compilation, official replay of the same object, exact registered compile audit, separate imported audit, 和 postflight hashes. Preserve its original receipt 和 object even if another target fails. |
| Target `FAILED_NOT_ACCEPTED` | The recorded build/replay/audit or integrity check failed. Any produced object is quarantined outside LEAN_PATH. Inspect the actual receipt/log before attributing a mathematical error. |
| Target `BLOCKED_MISSING_ACCEPTED_IMPORTS` | It was not compiled because one or more prerequisite objects were not accepted. This is neither a counterexample nor a failed proof attempt for that source. |
| Gate `FAILED_INDIVIDUAL_RESULTS_PRESERVED` | The loop finished with fewer than25 accepted targets. Individually complete PASS records remain usable; the whole25/43 claim failed. |
| Gate `ABORTED_NOT_WHOLE_GATE_ACCEPTED`, `INCOMPLETE`, or missing terminal receipt | Do not infer whole-gate acceptance. Preserve all partial evidence. A previously complete individual PASS requires its own unchanged source/object/receipt chain before reuse. |
| Gate `PASSED` | All25 sources and43 imported endpoint audits passed, with the235 accepted dependency pairs unchanged. This is a cohort result, not a proof or disproof of P196. |

A compiler exit1 with a diagnostic is a concrete elaboration/proof failure. A signal9, resource limit, transport loss, or empty log is not a mathematical disproof; report only the observed outcome 和 stated error class. A later repository-maintenance or upload failure does not retroactively erase a complete individual proof receipt, but does require recovery of that exact evidence before reuse.

The gate skips only descendants of unavailable accepted imports 和 continues independent targets. It never promotes recovery-generated `sorryAx`, failed replay output, quarantined objects, or incomplete audits. Allowed axioms are exactly `propext`, `Classical.choice`, 和 `Quot.sound`.

## Current review boundary

This supplement was prepared by read-only inspection of the frozen controller 和 actual prior receipts. It launches no workflow 和 executes no Python controller, Lean compiler, checker, cap query, or finite census. Root 和 the independent reviewer own the activation decision 和 final source-bound control review. P196 remains unresolved.
