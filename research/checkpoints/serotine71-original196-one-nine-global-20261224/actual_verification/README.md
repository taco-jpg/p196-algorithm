# Original Global3/9 actual-evidence intake

This is a data-only verifier for the frozen original three-module, nine-endpoint gate. It does not run Lean, the official checker, a shell, a network request, or imported controller code. Preparation grants no Joint, final207, Global, or P196 acceptance.

`GLOBAL_EVIDENCE_CONTRACT.json` pins the three original source/audit pairs, all nine endpoint names, the full original imported-audit text, the reviewed controller/restorer/hydrator, the accepted runtime, and the independently verified seven-input compatibility context. `original_contracts/` preserves the six original source/audit files as provenance copies; it contains no newly formalized result.

## Actual input contract

The verifier consumes the original Actions ZIP and raw `run-metadata.json`, `jobs-metadata.json`, `artifacts-metadata.json`, and `original-job.log`. The final published packet directory must be exact: it must not contain uncommitted local review files, Python caches, or object files. Every bootstrap member is compared with that complete packet inventory, not only with executable pins.

`ACTUAL_RUN_BINDING.template.json` intentionally contains null actual identifiers. Its nulls are rejected. A concrete binding must identify an observed completed run, its source commit, workflow path/name, exact final gate-pins hash, exact active-workflow hash, expected actual outcome, and complete packet-inventory hash. Those values are supplied only when the actual final packet and run exist.

The packet-inventory hash is SHA256 of the UTF-8 bytes of `json.dumps(inventory, sort_keys=True, separators=(",", ":"))`, where `inventory` maps each packet-relative regular-file path to `{"bytes": integer, "sha256": string}`. The `packet_inventory` function implements this definition without native execution. Include every published packet file, including preserved review metadata. The active workflow is a separate explicit input.

```bash
python verify_actual_global.py \
  --actual /absolute/path/to/actual-run-directory \
  --packet /absolute/path/to/exact-final-published-packet \
  --run-binding /absolute/path/to/ACTUAL_RUN_BINDING.json \
  --active-workflow /absolute/path/to/actual-active-workflow.yml \
  --output /absolute/path/to/new-independent-intake-directory
```

The output directory must not exist. Input evidence is never overwritten. The original archive remains at its original location and is bound by the actual API metadata, byte count, and SHA256. The intake output retains the raw observed metadata, original controller receipt, logs, and independent review. Its archive export manifest covers every member and rejects extra object or cache payload.

## Verification and failure semantics

Successful whole-gate acceptance requires the actual successful run and job, all final207 original dependency bindings, exact seven-input compatibility reuse, the full original runtime inventory and hydration provenance, all nine native stages in their strict configured order, identical actual `.olean` bytes throughout each target's compile/replay/audit, the original full expected-type audit, and only `propext`, `Classical.choice`, and `Quot.sound` in the actual endpoint axiom reports.

If a later module fails, the verifier may preserve a fully verified prefix. A prefix module requires all three successful stages, matching unchanged actual object bytes, all runtime/source/object/link guards, the original imported type/axiom audit, and the controller's completed-target record. Compiled-only, replayed-without-complete-audit, failed, and unreached modules receive no acceptance. A failed current compilation may leave one explicitly recorded partial object; that object receives no proof credit. Any unrelated source/object/runtime mutation prevents acceptance.

A failure before any native proof stage is retained as an unaccepted workflow/controller failure. If no controller receipt exists, the verifier does not invent a native-process count. Incomplete or contradictory evidence produces an unaccepted audit-error record. Previous outputs are never replaced when a corrected intake is required.

Exit codes are:

- `0`: the actual three-module/nine-endpoint gate passed all checks.
- `2`: an actual failure was preserved; the review explicitly states whether a fully verified prefix exists.
- `1`: input or evidence verification failed; no proof acceptance is granted.

All outputs keep `p196_status` equal to `UNRESOLVED`. Acceptance of these conditional original frontiers is not a proof or disproof of the conjecture. Canonical repository integration remains separate.

## Preparation status

The current verifier is prepared from the frozen controller output schema and already reviewed source/type contracts. No actual final207 restoration or Global run has been supplied or inferred by its preparation. The four Joint proof products require their own genuine acceptance and final packet binding. No old proof is compiled or replayed by this intake.
