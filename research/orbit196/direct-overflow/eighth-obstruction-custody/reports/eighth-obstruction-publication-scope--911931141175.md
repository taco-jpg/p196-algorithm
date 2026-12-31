# Original 6f47 immutable-evidence publication

## Selected scope

This disabled candidate adapts the successfully executed 646 publisher. Its only acquisition is the original archive from run 52987152792, job 164060378324, head bfc53e0aa2189b40d08760d87c9e4474738e9ee2, artifact 18337884844. The exact archive is 3438283 bytes with SHA-256 1be42c02a0d4d8b915a316bb531f46fe8344446719b835e5109005f6c014dc2c. No wrapper, original job-log request, second archive, compiler, provider replay, runtime restoration, target invocation or test invocation is permitted.

The workflow explicitly requests `contents: write` and `actions: read`. The only remote mutation is a POST to https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs. No refs, branches, commits, trees, workflow files or other repository state are written by the runner.

## Fixed publication allowlist

1. report: `local_firstentry_646137_v2/contexts/6f47e9/evidence/LEAN_VERIFICATION.json`; 115405 bytes; SHA-256 55c1e944b282cea50719d323b912771034fd8f508ad06306724b9beaa7b0e20a; Git blob 81ec6e4eacf2d9f0e3e3cdb45cb1253b0a18dd5e.
2. completion: `local_firstentry_646137_v2/contexts/6f47e9/evidence/COMPLETION.json`; 661 bytes; SHA-256 5146c363c7c06093aefde4e6e1d11c60d47168339c0694d8a04e08ef6133e15b; Git blob d74d2b140f098a7674b0cd396a752875aea50ad3.
3. source_consumption: `local_first_entry_consumption/6f47e9ca23a8d82a120f1a34b7ededd04edccbae.json`; 1913 bytes; SHA-256 6fac538d19446aa65189e6613cc7884fbe2c3daf0ffdd85ef6ba7fcbd5306764; Git blob c3ff0ce63c4401481e4a95d3f0562716ba94ebf1.
4. ready: `local_firstentry_646137_v2/contexts/6f47e9/READY.json`; 581339 bytes; SHA-256 74f713a3a808433f15f7cf71ff6959310f4f8bf57226d91b5273800f5ec9bccd; Git blob 0307f5bc0ce5c297b3e816734b4e46ff1e39fa0d.
5. stage_compile: `local_firstentry_646137_v2/contexts/6f47e9/evidence/logs/01_P196.Direct196Overflow.BSavedSevenPathEighthObstructions_compile.log`; 471 bytes; SHA-256 6d123a35b04b1829f3c23cb35d46df906d61140227d22bcbf20a463ac3b3ae00; Git blob 8b876b0e189898c53ba7012d2e27059af904808f.
6. stage_default_replay: `local_firstentry_646137_v2/contexts/6f47e9/evidence/logs/01_P196.Direct196Overflow.BSavedSevenPathEighthObstructions_default_same_object_replay.log`; 0 bytes; SHA-256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855; Git blob e69de29bb2d1d6434b8b29ae775ad8c2e48c5391.
7. stage_imported_axiom_audit: `local_firstentry_646137_v2/contexts/6f47e9/evidence/logs/01_P196.Direct196Overflow.BSavedSevenPathEighthObstructions_imported_axiom_audit.log`; 2536 bytes; SHA-256 51a5f7f488ccf3f48c5d2347139cca212f69474aec6cc966975c47f9cb155968; Git blob 34fdec98d1b07f147a763d60df9546c7de5aff35.
8. stage_full_literal_audit: `local_firstentry_646137_v2/contexts/6f47e9/evidence/logs/01_P196.Direct196Overflow.BSavedSevenPathEighthObstructions_full_literal_audit.log`; 471 bytes; SHA-256 6d123a35b04b1829f3c23cb35d46df906d61140227d22bcbf20a463ac3b3ae00; Git blob 8b876b0e189898c53ba7012d2e27059af904808f.
9. accepted_object: `local_firstentry_646137_v2/contexts/6f47e9/evidence/objects/P196/Direct196Overflow/BSavedSevenPathEighthObstructions.olean`; 1070064 bytes; SHA-256 70fc7ede4c66b314373eda1fc05dac74b7f5f4d8ede7b653e5b51350fab25de3; Git blob d2b905c3d4b2f981a4d7045e2998d37e15f4390d.
10. work_object: `local_firstentry_646137_v2/contexts/6f47e9/work/objects/P196/Direct196Overflow/BSavedSevenPathEighthObstructions.olean`; 1070064 bytes; SHA-256 70fc7ede4c66b314373eda1fc05dac74b7f5f4d8ede7b653e5b51350fab25de3; Git blob d2b905c3d4b2f981a4d7045e2998d37e15f4390d.
11. original_preflight_process: `p196-root972-hosted6f47e9-52987152792/pure_original_preflight/PROCESS_RESULT.json`; 241 bytes; SHA-256 0849e302b871fc2b13e61c0928dd5f46fa15a29f5785972d6fe6ca3839e1d8b8; Git blob 39a8b8fbb1617af3a2638ec8e9972734ee89e773.
12. three_preflight_process: `p196-root972-hosted6f47e9-52987152792/pure_three_provider_preflight/PROCESS_RESULT.json`; 241 bytes; SHA-256 444aff924bd9749f53ed2420a4591886bdc0d66676d10f59c1641a420d7d75df; Git blob 59859b5801e42fb439e69b702089eb091db9f989.
13. native_observation: `p196-root972-hosted6f47e9-52987152792/NATIVE_OBSERVATION.json`; 1062 bytes; SHA-256 2c481287547e8d8a324b7ed9d225ce4df881245d60a169c076eac3d4aac581b4; Git blob 308c07422d1e239567389f27e8d0efd4c1de6ed7.
14. native_process: `p196-root972-hosted6f47e9-52987152792/native_entry/PROCESS_RESULT.json`; 233 bytes; SHA-256 a9a73dde69f6fb3e3d41e54565c638951cc5743b94e32852dfa11863fabadcbb; Git blob af1dfac87aa5243bd08e56cbd71a7329710705ad.

The fourteen roles contain 12 distinct original payloads. The expected queue therefore has 13 entries including the final manifest; the inherited hard limit remains fifteen POST attempts. Identical raw bytes are posted once and every role retains its own original path and identity. The manifest is posted last. The manifest records original evidence before publication, while separate attempt/readback receipts record which writes actually completed.

## Verification before the first write

The runner first checks the exact current push, sole parent, only-added ACTIVATE path, controller, plan, workflow and independent review. It validates the original successful run/job/artifact identity, acquires the archive once, verifies its complete length and SHA-256, rejects duplicate/traversal/ambiguous/symlink/encrypted or excessive ZIP members, and reads the entire inventory with CRC, length, SHA-256 and Git identities.

All fourteen selected payloads have exact prebound original pins. The full report, completion, source-consumption receipt, READY, original source/audits/config/adapter/guard/plan/target, three original provider metadata pairs, stage logs and two identical object copies are joined before any POST. The historical preparation status remains a preparation-time statement; it is not substituted for the later consumed/pass receipt.

The two selected pure-preflight process receipts are exact previously published originals. Their complete original stderr transcripts must also show the existing fourteen and eight successful tests. Those transcripts and the other auxiliary original files are retained locally and in the manifest inventory, not posted as additional members. The original eight-test transcript has no separately held pre-publication raw pin; it is authenticated by the fixed complete ZIP, then receives its measured full member identity. No new test result is claimed.

## Failure and readback

The exact inherited publisher records each intended POST before dispatch, sends only fixed base64 raw bytes to the constant endpoint, requires the returned Git identity and a full raw GET readback, and never retries an unknown or unconfirmed outcome. A partial failure preserves the original archive, all selected and auxiliary bytes, metadata and every started/verified attempt in the new artifact. Terminal output is compact identities and receipts only, capped at 64 KiB.

## Review and activation

The plan and activation template remain disabled. Root alone may stage the exact controls, complete the distinct review and supply the real stage parent and review pin in one sole ACTIVATE child. The required review status is `PASS_HOSTED6F47E9_BOUNDED_BLOB_PUBLICATION_REVIEW`, with zero failures and exact script/workflow/plan/write-policy bindings.

All native acceptance, standard-axiom and original resource claims remain attached to run 52987152792. This publisher establishes byte custody and remote immutable blob availability only. It issues no new Lean result or canonical registry admission.
