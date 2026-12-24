# Original First38 artifact intake source

Prepared source only. No artifact, query, guard, solver, exporter, or Lean execution has occurred in this preparation.

This helper is bound to original run `51677262012`, attempt `1`, source `ea01db9befe4a29563e740044cfa6a0e9fb59403`. Root retains download and execution ownership.

## Interface

Required arguments: `--artifact`, `--artifact-id`, `--artifact-sha256`, `--run-metadata`, `--source-commit`, `--package`, `--proof-readback`, and `--output`.

Run metadata contains exactly the two original GitHub objects `{"run": ..., "artifact": ...}`. The package is the frozen First38 packet with 46 bound files, dispatch, actual preparation receipt, independent review, and workflow draft. The proof readback is the actual 9-module/62-endpoint record with SHA `1600e8152cbfd501d371eabc0214f4486049ecaaa1b20c2d3206a32f2f4d336a`. Output must be a fresh directory outside the package, with space for the original archive plus extracted evidence.

Use Python with assertions enabled; `-B` is suitable. The original readers are hash-pinned before import. Memory is bounded to 1 GiB. No download or runtime installation occurs.

## Verification boundary

Raw ZIP bytes must match original artifact metadata, size, digest, run, source, branch, and workflow. Every member is bounded, path/type checked, streamed through CRC, hashed, and preserved. Archived code is not executed. Frozen source/configuration bindings, preparation evidence, input records, worker log, complete query, and copied 9/62 evidence remain required.

Completed terminals call unchanged `direct38_records.checked_terminal`. Computational UNSAT remains an unchecked native refutation. A saved exact-candidate verdict becomes eligible only for the existing independently reviewed candidate intake `e7326b9d...`; this helper does not run that adapter or the exporter. Candidate-specific Lean verification still uses `Agent104.DFASafety.checkBooleanCertificate196_sound`.

UNKNOWN uses the exact existing common query-audit body with only its final completed-native-proof requirement omitted. Any candidate remains unvalidated. The original First35 reader is preserved as source provenance; its query is never read or re-emitted here.

A missing or inconsistent complete query fails after original-byte preservation. It writes `intake_incomplete.json`, never a fabricated terminal. The final `original_terminal_readback.json` is created only after all applicable checks pass. Every classification keeps P196 unresolved.

## Preparation evidence

Syntax parsing, file hashing, and exact AST comparison of the query-only derivative passed. No synthetic successful artifact was created. Independent source review remains required before actual intake.
