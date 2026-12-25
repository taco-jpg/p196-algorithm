# Fan-in parent portability through the hosted native gate

**Conclusion:** the fixed `1ecad.recovered` and `1f.recovered` APIs permit a complete tree to move to a fresh absolute directory, provided all original relative paths, bytes, directory/file modes and provenance remain exact. Old device/inode identities do not have to be recreated. Original child intake trees remain mandatory, but their `main` functions do not have to run again. This is a source-level conditional finding, not an observed relocated recovery result.

Unchanged `b9` has the required input API. The present `dd5` transport, `394b` wrapper and `3ae` workflow builder still require original `b00`, so a separate reviewed integration is necessary. No workflow-readiness claim is made.

## Relocation requirements

| Evidence | Exact source interface | Consequence |
|---|---|---|
| Complete original ancestry | `1ecad.saved_roots`, `validate_inputs`, `recovered` | Preserve `provenance/common_parent` and every `provenance/cohorts/<id>` tree. Every original `b00.recovered` validation still runs; no fabricated combined master or child receipt. |
| File and directory identity | `1ecad.tree_snapshot` | Snapshot fields are relative paths, byte counts, SHA256 and permission modes. Empty directories and original root modes are included. Symlinks/special files are rejected. |
| Device/inode/mtime | `1ecad.tree_snapshot` | These are compared before/after one file read to reject concurrent mutation. They are not serialized acceptance identity fields. A fresh inode is allowed. |
| Fan-in storage record | `1ecad.verify_output` | Original `storage_plan.json`, `storage_receipt.json` and `storage_journal.jsonl` bytes/hashes remain unchanged. Historical paths are not rewritten or dereferenced as current output roots. |
| After-fan-in journal | `1f.verify_storage` | `storage_receipt.original_output_root` is the historical absolute base used to reduce each original `entry.target` to a relative path. That relative path/binding is compared with the relocated snapshot. The base need not equal the current directory. |
| Original source Git evidence | `b00.native_source_verify`, `b00.recovered` | The current clean frozen repository must provide Git, the original `d788` base objects and exact helper paths. Archived bundles/deltas are validated again as metadata. Current Git observations do not replace original receipt observations. |
| Forest ancestry | `1f.original_forest`, `native_result_forest`, `parent_recovered` | Preserve each original cohort receipt and enforce maximum original branch depth plus actual later edges <=64. No synthetic serial `chain_length` is added. |

Byte equality alone is insufficient if modes, empty directories or relative membership are lost. Both fixed APIs reject absent ancestry; external references or symlinks cannot replace the required regular-file trees. A transport can deduplicate physical content only while restoring the full logical tree and retaining every original byte.

`1ecad.verify_output` binds complete original failed/skipped evidence and all own metadata. It does not require current files to reproduce historical storage journal link counts or inode numbers. `1f.verify_storage` checks the original journal's method counts, hashes, modes and copy-byte totals as historical evidence; the original `free_bytes_after` is not a measurement of the new job's free space.

## Exact integration barriers

### Transport

`dd5.original_input` accepts only `EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION`. Both `pack` and `restore` call it. Fixed `1ecad` instead reports `EXACT_MULTIPARENT_D3_D4_BINDINGS_RESTORED_NO_PROOF_EXECUTION`; fixed `1f` reports `EXACT_NATIVE_RESULTS_AFTER_REVIEWED_FANIN_RESTORED_NO_PROOF_EXECUTION`.

The smallest transport change is a separately pinned derivative with exact known helper/schema/status dispatch for these new types. It can retain original243 base CAS, actual delta partition, full file/directory/mode manifest, both archive identities, stream checks, fresh output and final original-content assertions. Original `dd5` stays unchanged. No receipt normalization or intake `main` is needed. A new truthful restoration action is saved outside `accepted_parent/intake`.

### Hosted wrapper and workflow builder

`394b.common` and `restore` hard-pin `b00` for the proof/input helper. `restore` loads that exact helper before `recovered`; `package` still pins original `446`. `3ae.actual_parent`, `unchanged_proof_controls` and `wrapper_plan` require the old receipt/control tuple, exact `dd5`, original packer and helper set. It also binds original-cohort staging, not a new post-fan-in staging record.

A separately reviewed successor must select only the actual fixed parent helper (`1ecad` or `1f`), call its `recovered` with the parent's unchanged original plan, and bind reviewed `3e30` for resulting native packets. Existing real GitHub first-attempt/branch checks, exclusive fresh native context/history, source bundle verification, runtime/compiler/checker, `b9`/`3207`, per-stage limits, same-object stages and failure retention must remain unchanged. The current wrappers/builders cannot simply receive a fan-in count and a different archive.

### Proof-plan and staging ABI

Unchanged `b9.main` calls `intake.utility(repo, proof_plan)` before it calls `intake.recovered(input_directory, original_input_plan, util)`. It requires identical intake path/hash in proof and input plans, then checks the exact existing tuple:

- `pairs`
- `source_plan_sha256`
- `intake_receipt_sha256`
- `modules_sha256`

For a direct fan-in parent, `1ecad.utility` invokes `controls` on the **proof plan**. That plan must therefore also carry exact `original_native_intake`, legacy/utility paths and hashes, fixed runtime and limits. The clean source freeze must retain all fixed helper/support bytes at their required tracked paths, including the old ancestry helpers. `b9` imposes no synthetic input master/chain requirement and no exact top-level proof-plan key set.

The first proof after fan-in uses `1ecad` as its input helper. Its result is subsequently packaged for `1f`; the original fan-in input cannot be relabelled as an `1f` receipt. A later proof uses `1f` only after an actual completed `1f` intake exists. New schedules must exclude all accepted source identities and preserve actual dependency order. No new source plan or target schedule was created in this review.

### Result packet

Reviewed `3e30.validate_gate` accepts fixed `1ecad`/`1f`, checks supplied original source-plan/receipt/map bytes, copied gate-input hashes, helper equality, exact native-input tuple and relative payload coverage. It does not require the supplied parent directory to equal an old absolute location. Its `master.input_artifact == parent_plan.get("transport_artifact")` permits the genuinely absent value for direct fan-in.

Original master/context absolute strings stay unchanged. The existing live-lock refusal using `native_history_root` still applies if that historical path exists. Frontier confirmed this precise interface and supplied review `8d62079b12123d953531c9f5617380cd12e4259912156ad8783eecce6e76c9c8`. The packer does not replace full ancestor recovery; adopting it in `394b` requires separate integration review.

### Fresh storage budget

Existing `394b.restore` requires at least 8,000,000,000 free bytes. A real future manifest must also support a sufficient current allocation budget for the complete restored forest, runtime/source/temp verification and new evidence. Unchanged `b9.main` explicitly calls `shutil.copytree(imported["payload"], out/"payload")`; that extra full payload copy remains required and must be budgeted.

A historical storage receipt cannot establish present capacity. Any physical immutable-link optimization must retain all logical regular-file paths/modes and must not chmod original shared inodes or omit ancestry. No storage optimization or mutation was attempted here.

## Smallest sufficient interface

1. Use an actual completed parent, its unchanged three primary files, full tree and exact four-field input tuple. Do not guess an accepted count.
2. Restore the complete original tree with a separately fixed transport dispatch selected from the already pinned input helper identity. Preserve original243 archive/manifest plus actual delta archive/manifest and all paths/modes.
3. Under the clean frozen source repository, call the corresponding unchanged `recovered`; record only a separate truthful restoration observation outside the accepted tree.
4. Stage/freeze the real new proof plan with the matching input helper, original control support bytes, actual parent tuple and accepted-source exclusions. Invoke unchanged `b9` with a new observed hosted/native context and unchanged resource bounds.
5. Package the original resulting evidence with fixed `3e30`; retain every original parent/cohort receipt and use fixed `1f` for the actual next intake.

No extra child-intake reconstruction step is required by the source APIs. These integration obligations are still outstanding; this report does not implement or activate them.

## Review scope

Only exact source and metadata were read. No helper was imported or invoked, no union/intake/transport was executed, no proof/predicate ran, no original source was mutated and no actual relocated tree was tested. The completed tiny low-level fixture result is a separate fact and does not establish full hosted provenance compatibility. `SOURCE_BINDINGS.json` provides full source identities and function locations.
