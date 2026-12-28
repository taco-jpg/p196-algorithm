# Leading7/16 source-preparer independent control review

Status: PASS_FULL_CONTROLS_AND_CUSTODY_UNEXECUTED. The selected source and controls are unchanged. Target source76b791928420da65d0c71833a24d3f37854634e5 remains UNCOMPILED.

Selected candidate: f36726598b6234ed9c8feb7f0e15b139a1769319; tree3a55f6034183d14d911927437ec405dfb19e474b; sole ROOT151 parent e46bcbb9418d402b3a57fd15c2abf9d7b1104299.

## Reproduction

1. Read REVIEW_INPUTS.json. Fetch only the explicitly listed ordinary payload pins and its fresh_metadata pin, with full-body Git/SHA256/byte checks. Do not recursively fetch references inside those bodies: they include historical originals, opaque archives and bundle-local commit identities that are not authorized retrieval targets.
2. Decode those ordinary bodies as UTF-8. Form texts as a map from Git blob SHA to the complete text, and metadata as the parsed FRESH_METADATA.json body. No truncation, inferred missing bytes or normalization is permitted.
3. Evaluate HASH_HELPER.js and GIT_HELPER.js in the same JavaScript review environment. The Git helper expects the exact hash-helper source to be available through load("RootRecoveryUtilitiesSource"); set that store to the complete HASH_HELPER.js source. H is the hash helper result and G is the Git helper result.
4. Evaluate the complete REVIEW_VERIFIER.js function with {manifest: parsed REVIEW_INPUTS.json, texts, metadata}, H and G. This performs text, JSON, canonical-tree and static predicate checks only. It does not execute Python, Lean, Git commands, a workflow or any original acquisition.
5. Serialize the returned object with JSON.stringify(result, null, 2) + "\n". The exact result is CHECKS.json: 3878 PASS, zero FAIL. The optional separate author static reproduction has2818 checks; the author canonical overlay algorithm has862 checks. The complete independent and reproduced results are retained separately.

## Review adapter history

HISTORICAL_REVIEW_VERIFIER_v1.js preserved one reviewer-only schema projection error: it compared baselineAdmission.actual_input instead of baselineAdmission.actual_input.native_input. REVIEWER_ADAPTER_NOTE.json records the exact one-expression correction. No subject source, control or author metadata was altered. REVIEW_VERIFIER.js is the operative version.

## Custody and authority

All76 primary author payloads totaling9695021 bytes and14 ordinary inherited runtime bodies were fully read. All116 runtime paths and66 complete canonical trees were independently checked. Seventy saved archive parts and one source bundle were checked through ordinary pinned manifests and tree metadata only; their bodies were not read.

The detached peer commit contains evidence only and is not an execution parent. Root alone performs any first activation, original acquisition and eventual semantic/native admission. Current actual source-freeze and native-result fields remain null.
