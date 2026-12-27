# Fixed archival maintenance candidate

This directory contains inert controls for preserving the fixed post-Root130 archive through Root139 and its explicit completed CI5 evidence addendum. It does not activate any Lean source. P196 and First228 remain unresolved.

The payload has 438 archival files, including 59 inert Lean snapshots. Its 14,680,157 exact UTF-8 bytes are split into 37 independently saved parts. The complete payload identity is computed-only; use payload_index.json and concatenate the part bodies in order without separators. Every payload file is independently bound by bytes, SHA256 and Git blob identity.

The runner requires a fresh branch push on research/d64b-post-root130-archive139-ci01, attempt 1, an exact Root release, and a candidate whose sole parent is main commit 3e0c7263518870ccc0c21c3b7e2b8156b75a9623. Root must separately review the candidate tree and inherited workflow triggers before activation. Nothing in this preparation authorizes a ref update.

The runner creates a detached local worktree at that base, adds only the fixed archive, and invokes the seven existing maintenance commands once in their original order. Each gate has the existing 1,800-second timeout; the workflow timeout accommodates all seven commands and evidence upload. It stops on the first failure and preserves the raw result before parsing. There is no gate retry, dependency rebuild, Lean compiler dispatch, kernel replay, axiom audit, original evidence request, or remote publication.

Catalog output paths are loaded dynamically from the unchanged tools/research_catalog.py OUTPUTS after its write gate succeeds. Binary and text outputs are preserved as exact base64 bytes. All other changes are rejected. The unchanged verify.py --changed command is run without --report-json and with no changed active Lean, registry, verifier, Lake, toolchain or axiom-policy file.

The runner emits the exact publication tree, staged path identities, all gate logs and generated catalog bodies. It creates no commit and performs no push or remote ref operation. Root owns the later fresh main guard, independent final binding and one expected-parent publication.

The historical Archive130 import-wrapper failure is retained as provenance. This runner uses the corrected sys.path import mechanism from the successful continuation. No prior maintenance or compiler invocation is replayed.

## Durable evidence publication

A separate archive-publication job receives only the completed maintenance artifact from this same workflow run. The existing maintenance job retains contents: read. Only the publication job has contents: write, and only its publication command receives GH_TOKEN explicitly. Checkout credentials are not persisted. The publisher performs no gate, source, compiler, evaluator or ref operation.

The standalone publisher verifies its exact input, Root release, program identities, artifact identity metadata and any recorded invocation binding. It preserves every downloaded JSON/log file as exact immutable byte chunks, including failed gate evidence and the complete generated catalog payload. It additionally decodes and checks the catalog's base64 file bytes for direct preservation. The complete raw payload remains preserved if catalog inspection fails. The small durable manifest reports inspection errors and maintenance status separately from publication success.

Publication is bounded to 160 Git blob creates, 2,000,000 bytes per blob, 1,500,000-byte chunks, 64 evidence files, 128 MiB raw evidence, 128 MiB decoded catalog data and 192 MiB combined preservation. The complete planned blob count is checked before any write. Authenticated requests reject redirects and have no retry. Main publication still requires Root's separate final binding and expected-parent ref action.
