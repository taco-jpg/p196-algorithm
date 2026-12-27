# Partial three-action preservation and continuation API

Status: SOURCE_ONLY_API_NOTE. No transporter or continuation approval is granted by this document.

## Exact observed boundary

The selected producer is `65983167dae5fd53d1c5da1d2f94db786c0bb77d`, run `52175509839`, job `161340466677`, attempt1. The saved outcome packet is `7d956bef2f7e54c80b1e0cc5d7ecaa197a53baf5`, under `calculation/direct196_odd_overflow_5c8c/verification/b_odd_gap_eleven_resume_three/native_full_audit_failure/`. Its complete `failure.json` and `actions.original_stdout.json` bodies were authenticated. The once-acquired raw log remains at `4d42e3069e931a14b3fdc08afe47827384c5bb71`; it was not requested again for this note.

The 28 prerequisite commands and 8022 tests passed. The first fresh target, `P196.Direct196Overflow.BFivePhysicalGap`, global03/local0, passed strict-build, official same-object replay and imported-endpoint audit. Its explicit full-type audit failed. There are zero newly complete four-action target contracts, and the other 27 targets were unattempted. The three previously complete J targets retain their original full6 and 12 successful actions.

The unchanged mathematical source is 21453 bytes, SHA256 `335a093e2ad1051f8bbb1dd556ffd6aaf123674643483662410046bd2a22ef76`. The original failed full6 audit is 2325 bytes, SHA256 `f70098e08faef12c6016828f2813bb43b99e22db4231211ac1b1206e3ef4d7cf`. The 3098-byte failed log is SHA256 `7b6fdc4c33bbc92d27a34e6461aadea758f7b14be94decd491183d1100ec5d08`. Root owns the audit-only repair; this note does not modify either source or audit.

The artifact identity 18001314528, size 475978200 and digest `a342a356d285a948b4edf6cdcd02541be2ec894b3176f50b6d8cbeb61c0e118e` are saved metadata. The owner had not acquired its ZIP or the PhysicalGap object at the recorded boundary. No object hash is present in the saved failure packet.

## Minimal ordered original selection

The source-derived selection is exactly 36 texts and two binaries, 38 original members. The first member is the observed failed full-audit log. It is a failure-evidence sentinel, not an acceptance sentinel. The following order is also saved verbatim in `ordered_members.json`.

```text
targets/03_BFivePhysicalGap/explicit-full-type-and-axiom-audit.log
policy.json
intake.json
runtime.json
execution.json
accepted_input_origin_receipt.json
parsed_imports.json
original_j_three/restoration.json
original_i/restoration.json
original_three/restoration.json
original_j_three/artifact.current.json
original_j_three/run.current.json
original_j_three/job.current.json
original_i/artifact.current.json
original_i/run.current.json
original_i/job.current.json
original_three/artifact.current.json
original_three/run.current.json
original_three/job.current.json
original_two/artifact.current.json
original_two/run.current.json
original_two/job.current.json
original_one/artifact.current.json
original_one/run.current.json
original_one/job.current.json
original_eight/artifact.current.json
original_eight/run.current.json
original_eight/job.current.json
targets/03_BFivePhysicalGap/execution.json
targets/03_BFivePhysicalGap/target-0.json
targets/03_BFivePhysicalGap/AuditTarget0.lean
targets/03_BFivePhysicalGap/strict-build-0.log
targets/03_BFivePhysicalGap/official-same-object-replay-0.log
targets/03_BFivePhysicalGap/audit-imported-endpoints-0.log
payload/sources/P196/Direct196Overflow/BFivePhysicalGap.lean
audits/BFivePhysicalGap.lean
payload/lib/P196/Direct196Overflow/BFivePhysicalGap.olean
original_j_three/original.zip
```

The 27 common texts comprise six basic records, three CURRENT restoration envelopes and 18 CURRENT API replies. The nine target texts include all four logs, the local execution and target0 records, the generated imported audit, the unchanged mathematical source and the original failed full audit. The two binaries are the partial PhysicalGap object and the opaque `original_j_three/original.zip`.

No `acceptance.json` is selected. The earlier J0..2 objects and local contracts remain inside the opaque originalJ3 carrier. The failed producer's original job log is already durable and is not selected for another acquisition.

The owner has separately authenticated the existing 6870-byte extractor, SHA256 `15f97279ee62cbed566c67bae1dbaa665d7508ec9b849aa2df05471942fc67fc`, Git `345bf0da1981a3548fe2f2417a45cb89d9a3a169`, and its unchanged reader/workflow context. Existing caps remain 1MiB per text, 16MiB per binary and 10000 paths. This note does not change or independently approve that transporter.

## Current envelopes, nested history and provenance

The three CURRENT envelopes are `original_j_three/restoration.json`, `original_i/restoration.json` and `original_three/restoration.json`. Each must remain bound to this failed producer's actual identity and current restoration context. The 18 current API records cover artifact/run/job for originalJ3, I, three, two, one and eight. They are current snapshots of the restored compact-producer contexts; they are not substitutes for the new failed native producer's own run/job/artifact metadata.

The nested originalJ3 archive retains the existing historical J plan31/full98 plus definitions3/124 actions. Its prior I contract still retains one/full2/four actions. Those historical plans and original values remain unchanged. Restore the nested chain from one new outer acquisition and authenticated seed bytes; do not issue duplicate nested archive GETs.

The exact raw323 authority reconstructs335 through the existing eight, completed-three and I contracts, followed by the three complete J targets to 338. Preserve `accepted_input_origin_receipt.json` and the exact original context references. Do not fabricate a raw335 input file or hash where the existing protocol reconstructs that object.

## Record shapes: observed versus source-derived

The saved stdout establishes the three passed actions and failed fourth action. The original exported global/local JSON bytes and object hash still need owner custody. The following shapes are consequences of the exact current source, not newly acquired records:

| Record | Source-derived expected state |
| --- | --- |
| Global `execution.json` | `FAILED_INCOMPLETE`; only the original three targets are complete/full-audited; `fresh_native_modules=[]`; PhysicalGap remains active; no promoted PhysicalGap global target leaf |
| Global03 local `execution.json` | `status="running"`; one completed local target; three utility actions; passed local target leaf; separate failed `full_type_audit` |
| Local `target-0.json` | Passed utility contract for source335a, local predecessor list/map empty, original object hash to be authenticated from custody |
| Failed full audit | Original f700 source and 3098-byte log retained separately from any repaired current audit |

The utility's local `passed` status covers its three actions. Global completion requires the additional full-type audit, so local status cannot be promoted by interpretation alone.

## Concrete continuation requirements

1. **There is no current phase-resume hook.** `gate_utility.run_targets` always performs strict-build, replay and imported audit. The runner also starts `generated={}` and creates the global03 target directory with `exist_ok=False`. Calling the unchanged utility for PhysicalGap would rebuild and replay it. A future explicit adapter must validate and retain those three original actions, then run only the repaired full audit.

2. **Keep the partial object separate from complete ready inputs.** The gate-complete ready context remains 338. The corrected full audit needs a staged inventory of 339 containing one separately authorized pending object. Existing `check_inputs` expects the complete ready set, so it needs an explicit pending-object boundary. Only after the repaired audit passes may the PhysicalGap object become ready339 and supply the remaining 27 targets.

3. **Preserve failed evidence.** The utility opens each action log with mode `w`. Reusing the old full-audit destination would overwrite the failure. Keep the original local execution, target0, audit source and all logs verbatim in an immutable restored cache; put the new corrected audit and current result in separate paths/records.

4. **Validate before payload copies and before new work.** Authenticate the complete source335a, actual object hash, target0, three passed original actions and their logs, generated imported audit, failed audit/log, producer identity, nested originalJ3 contract and all current restoration/API records. Existing `restore_j_three` validates the earlier three complete targets; it does not validate this new partial contract. A new descriptor/validator and corresponding genuine negative fixtures are required.

5. **Preserve full types, axioms and object identity.** Bind the corrected full audit separately while keeping the mathematical source and object unchanged. Its six axiom results must match the retained strict/imported maps. Verify source/object identity before and after the one new audit. Keep the same compiler/checker identity, one CPU, `LEAN_NUM_THREADS=1`, 1200-second proof action limits and 8GiB address-space limit.

6. **Acceptance must express mixed origins.** Current `accept.py` expects all four fresh actions in one current context, fresh112/reused12, and `reused_mixed_phase_origins={}`. No complete original global PhysicalGap binding exists to copy. A future mixed leaf must retain three exact original action records and one separately bound current full-audit record. Original commands and log paths stay tied to their original producer. Promote the mixed target only after the corrected audit passes.

7. **Preserve the original failed plan.** The659 producer's 28-fresh/full92 plus definitions3/112-action plan remains historical. Its incomplete global execution is never rewritten into success. Current continuation accounting belongs in new records, while all original before-values and origin fields stay exact.

## Exact successful continuation accounting

| Boundary | Count |
| --- | ---: |
| Original base inputs |335 |
| Previously complete J targets |3 |
| Complete ready inputs before repair |338 |
| Partial object staged only for repaired audit |1 |
| Ready inputs after repaired audit succeeds |339 |
| Remaining wholly fresh targets |27 |
| Remaining mathematical targets/full assertions |26 /86 |
| Remaining definition targets/signatures/theorem credit |1 /3 /0 |
| New successful actions required |1 +27*4 =109 |
| Retained successful target actions |12 +3 =15 |
| Unchanged reused-input actions |48 |
| Cumulative successful target actions |124 |
| Final object context |366 |

The failed audit is not a successful action. New full audits number 28: the corrected PhysicalGap full6 plus the remaining full86. The original three full6 remain retained, giving the unchanged total 30 mathematical targets/full98 plus one definitions3 target. All 31 full signature audits remain nonempty; the definitions target contributes zero theorem credit.

The mixed target stays global03/local0. Remaining global indices are04 through 30, each with local0. The definition target remains global22, the 19th target among those remaining 27; it keeps empty theorem endpoint lists and its three definition signatures.

## Source basis and review scope

The exact run/accept bodies are byte-identical to the previously reviewed8bcf bodies and were rebound through the whole current659 unchanged-payload record. The complete current utility body was read directly. Source pins, the precise saved-outcome pins, 34 bounded checks, all 27 remaining names and the exact selection are in `source_api_inventory.json`.

This work used only saved immutable source and outcome records. It did not acquire original endpoints, archives or objects; execute a compiler or fixtures; author a controller; mutate refs; claim compact custody; or approve a continuation.
