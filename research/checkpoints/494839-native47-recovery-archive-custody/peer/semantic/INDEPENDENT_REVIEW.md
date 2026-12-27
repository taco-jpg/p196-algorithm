# Independent archive fixed12 remaining-half review

Status: CLOSED_SOURCE_REVIEW_FIXED12_EXECUTION_PENDING.

Current fixture:1c9713b7bdf5141025430517edcc962a1d27414b,71771 bytes,SHA256 d915d947bec254178eb57fd49f4fcef1168396ad970ded25737c10ec6d54b15b.
Reader:38e658489f302f0242ef2399429d48440484cddd,41521 bytes,SHA256 996a8bb8c7decd4037e5bf6df247bf11f09045f2b8c8fdcf52f200ef92788a56.
Contract:0a8ad7750ea32457499858e80e59a57f74cc0eec.
Current full API:b93972170b80295601cdc4d8d62ba5f1018b7ee1.
Current full-body comparison:2b5afaf6774cade5b8eb2fd5ef64c89572ff0244.

## Scope

Complete cases07–12,run_mocked_main,fixture main and their full called helpers and reader bodies were read. The comparison retains19 fixture and17 reader function/class bodies, full type/body pins and exact UTF8 intervals.332 static identity/delta checks and20 scoped semantic criteria pass.

Root independently owns cases01–06, workflow, full API/inverse/current INPUTS and final immutable boundary. This report closes only the assigned complementary layer.

## Preserved defect and exact correction

Original fixture539c0dc omitted the reader success suffix _IN_GIT in two string literals. Case11 consequently compared the wrong status; run_mocked_main.atomic also missed the real success write, bypassing the late_finalization and final_receipt_failure injections used by case12.

Original blocked comparison7bd7ab8f1753efae0393a148da74aa5c00864d51 preserves both manifestations and all full bodies. Exact inverse d1592714f6cc7e02c87b8c29c7e0a2c4ccda830c changes only those two literals, adding14 bytes. Current fixture matches the actual reader status. Reader38e658 and the entire case12 body remain unchanged.

## Source findings

Cases07–08 exercise exact17-member ZIP inventory, bounded safe paths/expansion/member bytes, exact retained metadata/process history and strict sole base64 result-marker identity. Marker mutations update process pins, so the semantic marker checks are reached.

Case09 uses the actual put_blob body under a mocked request layer. Unknown create/readback outcomes stay pending and cannot be retried or adopted. Successful cached receipts are copied. Case10 preserves all17 member bytes, the exclusive raw UTF8 copy, every part offset and pin, and byte-exact concatenation with no normalization.

The real main writes and fsyncs its exclusive latch and started receipt before the data request. Whole archive publication precedes member interpretation. The mocked main retains partial/full archive bytes and the unfinished publication journal. Corrected late-failure injections exercise final-hash, receipt-write and post-finalization deadline revocation of COMPLETE and zero exit.

All assigned cases use invented payloads. Network/process entry points are denied around preflight and all tests; only explicit mocks replace them. Any denied attempt prevents fixture PASS, even if caught inside another helper. Original first-request UNKNOWN history and zero native/object/ref/adoption scope remain explicit.

No additional concrete source defect was found in this assigned layer.

## Limits of this verdict

No Python AST, fixture, reader, archive extraction, network, subprocess or native invocation was performed. This is source review, not an observed12-case execution result. The current fixed12 run and Root final release remain separate obligations. A reviewer-only JavaScript static-check parenthesis error was corrected before any subject operation; its history is retained in the comparison.
