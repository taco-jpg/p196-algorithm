# Completion38 original-evidence acceptance validator

Status: source candidate; actual Completion38 outcomes remain unknown. This packet does not authorize acceptance or execute a proof.

## Frozen identity

- Repository: `taco-jpg/p196-algorithm`
- Original run: `51837672214`, push attempt `1`
- Activation head: `216911619d10d33b2dd52375322bb3625fb5a84c`
- Branch: `research/ffba-completion38-20261224`
- Selected cohort: 41 modules / 97 endpoint audits over the unchanged 509 accepted tuples.
- Source commit: `305c49cfc63d5f3c3141a96e86524b5c58c431be`
- Final runner: `6b37c271db8240ea5d55e0fc019a906f2651e1df36b7f7bb634c4097c50be284`
- Final workflow: `c1307a9f2b347b95559681b495b9b672ed07db6401f1d25476a9a6f4bf0c2018`
- Validator: `3739258a5b8d13cc7136f3f26acfdd9292d8bda81d52106298515b8076a93989`
- Binding file: `07e93ae3874859e38a1457ed92da81ca7b8d07a58c99323abf94cc0b6f9ce99c`

The original37 validator is retained as a source-design reference. It was not rerun. This successor reads the single original hosted38 ZIP, uses separately authenticated original receipt frames, 和 derives the actual extension without predetermined pass counts.

## Required handoff from Root

Supply the already collected original ZIP, a completed copy of `context.template.json`, 和 a receipt directory containing `receipt_index.json` plus every exact raw receipt body. Root remains the sole original log/artifact collection owner.

The context must bind the actual job ID, terminal job/run metadata, original artifact ID/name/size/SHA256, artifact run/head, original job-log hash, receipt-index hash, 和 original gate/intake/plan hashes. Replace the template status with `ROOT_COLLECTED_ORIGINAL38_EVIDENCE` only after those facts are available. Null placeholders are deliberately rejected.

The expected artifact name is:

```text
p196-accepted509-completion38-51837672214-1
```

The context SHA256 is an external CLI input. A context file cannot authenticate itself. Root should bind the exact source/context/index hashes in the execution handoff.

## Original receipt framing

The fixed preservation step emits each existing receipt using:

```text
RECEIPT_SHA256 <sha256> <archive-relative-name>
BEGIN_FULL_RECEIPT <archive-relative-name>
<original UTF-8 JSON bytes>
END_FULL_RECEIPT <archive-relative-name>
```

Retain the original byte body, including its original final newline. Strip only the transport timestamp/chunk prefixes handled by the sole Root collector. Do not parse 和 reserialize the receipt. Each indexed body must match its advertised digest 和 the ZIP member byte-for-byte.

`receipt_index.template.json` describes the index. Expand its frames to the entire emitted set. Under both `restored_original509/` 和 `new_proof_gate/`, the workflow frames existing:

```text
recovery_receipt.json
reuse_prepare_status.json
prepare_status.json
intake.json
new_target_gate/receipt.json
lean/verification/*/*/receipt.json
```

The validator derives that exact set from the central directory 和 rejects missing, extra or repeated frame names. It does not fetch or reopen the full job log.

## Required original ZIP layout

The archive has no extra enclosing directory. The fixed preservation step retains:

```text
published_controls/
published_sources/
published_intake/
execution_inputs/
workflow.yml.txt
restored_original509/
new_proof_gate/
runtime_and_workflow_records/
```

The validation reads the current published bindings 和 selected source text; the exact plan/intake/gate; restored receipt, payload manifest 和 three recovery logs; all inherited509 source/object pairs under `new_proof_gate/lean/`; every available attempted target receipt/source/log; imported audit sources/logs; successful objects; 和 explicitly quarantined/interrupted objects. It does not scan old historical proof inventories or runtime payload entries.

Current target evidence is expected under:

```text
new_proof_gate/plan.json
new_proof_gate/intake.json
new_proof_gate/accepted509.json
new_proof_gate/new_target_gate/receipt.json
new_proof_gate/lean/P196/.../<Module>.lean
new_proof_gate/lean/P196/.../<Module>.olean
new_proof_gate/lean/verification/<underscored-module>/<timestamp>/receipt.json
new_proof_gate/new_target_gate/<underscored-module>_audit.lean
new_proof_gate/new_target_gate/<underscored-module>_audit.log
```

Recorded absolute paths are evidence strings only. They are mapped into the ZIP beneath the recorded original work path whose basename must be `p196_exact509_completion38`; they are never followed as local paths.

## Execution contract

The following is the eventual command shape, not a command executed during preparation:

```bash
python3 /absolute/path/validate_original38.py \
  --artifact /absolute/path/original38.zip \
  --context /absolute/path/context.json \
  --context-sha256 EXACT_CONTEXT_SHA256 \
  --receipts /absolute/path/root_original_receipts \
  --output /absolute/path/fresh_acceptance_output
```

The output must be fresh 和 disjoint from the source packet, original ZIP, context 和 receipt directory. The program has no network, subprocess, project-import, compiler, checker or intake API. It opens the original ZIP once after verifying its complete byte hash 和 size.

The source-only preparation performed one `ast.parse`, recorded in `ast_parse_receipt.json`. The validator itself has not been imported or executed.

## Acceptance 和 outcome handling

A target enters the extended core only from an original `PASSED` record backed by the exact source, builder receipt, compile/replay commands 和 successful statuses, registered compile axioms, imported audit source/log/inventory, 和 original object hash. Imported proof dependencies must already be accepted.

Failed, blocked, interrupted 和 unreached targets remain in `outcomes.json`. Failed/quarantined or partial objects are never accepted. A failed imported audit may follow a successful builder; that original distinction is preserved. A partial terminal gate can contribute only its completely verified earlier passes.

The three restored native37 objects remain part of the inherited509 authority. Their custody receipt is checked separately 和 adds zero acceptance.

Successful outputs include:

- `accepted_core.json`: exact ordered509 prefix plus actual verified new passes.
- `accepted_manifest.json` 和 `accepted_new.json`: corresponding rich source/import/object records.
- `accepted_source_object_index.json`: exact original ZIP member locations 和 hashes.
- `outcomes.json`: complete41-row outcome partition with no invented results.
- `evidence/`: original receipt bodies, current source snapshots 和 attempted logs.
- `checks.json`: all validation results 和 selected original member hashes.
- `review.json`: final success marker, bound to the exact validator/context/index/ZIP.

Only a final `review.json` with `status=PASS` 和 no `failure.json` authorizes consuming the derived metadata. Any failure leaves diagnostics 和 no acceptance authorization. Any discrepancy requires review of the exact original evidence; the validator never repairs, rebuilds or retries a proof.

## Bounded reads

Central-directory bounds: 100,000 members 和 8 GiB total uncompressed bytes. Selected text/log member cap: 16 MiB; selected binary cap: 256 MiB; aggregate selected streamed bytes: 4 GiB. These are reader bounds only; all proof limits remain unchanged. Encrypted entries, symlinks, unsafe/duplicate names 和 unsupported compression are rejected. Selected members receive CRC/length/hash validation; inherited object bytes are not extracted.
