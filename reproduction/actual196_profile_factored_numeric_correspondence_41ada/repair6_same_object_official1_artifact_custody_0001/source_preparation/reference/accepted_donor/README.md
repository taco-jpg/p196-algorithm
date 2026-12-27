# Current source correction: integer elapsed journal

The original source at9a9d05e1 has a blocking cross-phase defect: it records a floating duration but rejects floats when the next phase reloads the journal. The collector now stores integer milliseconds. Strict JSON and all acquisition/custody limits are unchanged. The historical285author and209Root source projections remain retained; they did not cover this journal-type mismatch. The current17comparison delta and blocking finding are in validation/integer_elapsed_delta_result.json and history/integer_elapsed_finding.json. Independent review of this exact corrected packet is still required. No archive or collector call has occurred.

---

# Factored repair6: distinct first-artifact custody preparation

## Status and scope

This is an inert source packet. It has not downloaded an artifact, inspected a ZIP directory, opened a selected member, invoked the compact-manifest reader, compiled a source, or run a proof. All new execution fields are null or zero. Root must obtain an independent source verdict, publish the exact candidate and once-only reservation, and activate the new branch before the program may acquire anything.

The original compile source is 1d31ac2bf5317daf23e19067d0810ba5138765b1, run 52063130207, job 160980553881, attempt 1. Its existing log request is permanently spent: one request, no returned log body, zero log decoder invocations. That contract remains unchanged. The new collector never requests a workflow/job log and never runs the old 23-role stdout decoder.

The new scope is exactly artifact 17957670566, 913,163,051 bytes, SHA-256 22241135f6d0f28ab0e2fca64fe77855f890f0fcfc77e5bc7fc86258dafad667. Provider success and artifact metadata are not compiler or mathematical acceptance.

## Ordered custody gates

1. **Source and provider binding.** The collector checks every frozen source-manifest row, its own source, the exact installed workflow, the reviewed selection and contract, the immutable independent review, and Root's once-only reservation. The candidate must have the reviewed source packet as its sole parent. Provider metadata must show one push run for that source, one attempt-1 job, and the exact original compile and artifact identities.

2. **One original request.** The durable Root reservation precedes activation. A local exclusive intent record and permanently closed request counter precede the exact archive endpoint call. The program permits one 302 response and one unauthenticated HTTPS body GET to an allowed storage host. It does not follow another redirect or retry an HTTP, transport, digest, or size failure. Authorization is never forwarded to storage. Signed URLs and credentials are never written to receipts or logs.

3. **Whole raw archive staging.** The stream has an exact 913,163,051-byte limit, a 1 GiB hard envelope, a 1,200-second elapsed download deadline, 60-second socket timeout, and 1 MiB chunks. The complete untouched bytes are hashed, fsynced, renamed, and made read-only before any archive-directory inspection. A failed or partial download remains separately named and cannot become eligible custody.

4. **Durable held copy before member inspection.** The pinned upload action stores the opaque original ZIP plus acquisition journals as a separate artifact, using compression level 0, no overwrite and 30-day retention. The seal checks that new artifact's ID, exact run/source/name, container digest, size envelope and at least 29 days of provider retention. Its container digest differs from the original inner ZIP digest. No ZIP member is opened unless this seal passes.

5. **Bounded directory metadata and fixed selection.** Only after the seal, the program rechecks the locally held whole archive identity, bounds the EOCD/ZIP64 directory, and inspects directory metadata. Limits are 250,000 entries, 128 MiB central directory, 1,024 UTF8 bytes per member name and 64 GiB aggregate declared uncompressed size. These are policy bounds, not observations about the unknown archive. Absolute paths, traversal, backslashes, controls, NUL truncation, duplicate/case-alias names, encrypted entries and nonregular Unix types are rejected. The selected payload limits remain 16 MiB per body and 64 MiB total. Selected entries must be regular stored/deflated members with bounded declared ratio, actual size and CRC.

6. **Current member bytes only.** selection.json freezes 38 exact member names. The first 23 correspond to the original reviewed producer's fixed current roles; 15 additional names preserve current context, installed/staged object mirrors and the exact current source/plan/import/endpoint/protection contracts. Seven static source/contract members are required and hash-pinned. Dynamic absent members remain explicitly absent. There is no suffix matching, alternate path search, historical member payload read, extractall operation, source import or execution. Output filenames use fixed role names instead of archive-controlled paths.

7. **Immutable raw Git blobs.** Each distinct selected byte sequence is posted only to the repository's git/blobs endpoint. The returned Git object ID and one exact raw Git blob readback must match independently computed length, SHA-256 and framed Git SHA-1. Duplicate selected occurrences are still read and recorded in order, but reuse an already verified identical blob from the same execution. An ambiguous/failed POST or readback is not retried or treated as published.

8. **Compact manifest and later review.** The collector prints at most one 256 KiB custody manifest containing original/recovery identities, held-copy metadata, counters and ordered raw blob descriptors. It never emits base64 member bodies. The separate pure V8 reader authenticates the complete retained new stdout before JSON parsing, checks one timestamped key-order-independent marker, rejects duplicate JSON keys and lossy number forms, and returns only exact manifest text and descriptors. It is a new protocol, not a reuse of the spent log decoder. Root must review the actual recovered member bytes separately before any strict-compile or FULL claim.

## Selected byte and archive-root boundaries

The original workflow includes absolute /workspace and /tmp paths and repository-relative paths. The official upload action's least-common-ancestor convention gives the proposed exact names relative to '/'. The original mutable actions/upload-artifact@v4 resolved commit was not observed because its original log body is unavailable. This packet does not invent that resolution. A current archive layout differing from the frozen names stops selection after the raw archive is durably held. No silent name adaptation is permitted.

The new workflow pins actions/checkout and actions/upload-artifact by immutable commits. The source references include the reviewed current upload path-search and output code, their MIT license, and exact locators. Those reference files are not run during this preparation.

## Permission and failure limits

The GitHub workflow requires contents:write for immutable blob creation and actions:read for fixed provider metadata and the original artifact. GitHub does not expose a blob-only contents permission: contents:write is broader at the platform layer. The collector's code permits only GET reads and POST /repos/taco-jpg/p196-algorithm/git/blobs. It contains no ref, tree, commit, issue or main-branch write. Checkout credentials are not persisted. The separately pinned artifact-upload action is authorized only to create the two named held/evidence artifacts with overwrite disabled.

On any **selection or Git publication failure**, the verified held archive already exists. An always-run upload also preserves selected staging and journals. Recovery must use that new held-copy locator under a separately reviewed Root scope; it may never reacquire the spent original. The full 913 MB archive is not claimed to reside in Git.

If acquisition or the first held-copy upload fails before a durable copy exists, the program reports that failure honestly, preserves whatever local full/partial bytes remain, attempts the fixed holding upload, and performs no member inspection. The Root request remains spent. A runner loss plus upload failure cannot be transformed into a durable-copy claim.

The compact reader also permits an honestly incomplete preflight manifest with null unobserved job/review fields. Such a result is always incomplete custody, never a successful trace or mathematical acceptance. Unknown publication outcomes are retained, not guessed.

## Activation and independent review

execution_gate_templates.json is a template, not an activation. Root must fill an immutable independent-review descriptor and its own exact reservation, add those two files, and install the exact workflow.yml bytes at the named .github/workflows path. The later source commit/run/job are currently null. The collector discovers and binds its one actual provider execution before its first body request.

The independent review must inspect the new code and format bounds, current original/artifact metadata, all 38 member paths, exact required source pins, permissions, source-manifest/dispatch consumers, held-copy barrier, no-retry behavior and compact output reader. All historical accepted proof and source validators remain unreplayed.

This packet leaves compiler success, target object acceptance, same-object replay, imported axiom audit and P196 unresolved. It changes no Lean source or accepted dependency and supplies no proof result.


## Current workflow context repair

The previous source-only Python and compact-parser review remains retained. Its first activation, run52073197611 attempt1 at972fc330bc3cc7214f5f703e1a4b67175b31ddca, failed before any job existed: zero artifacts, zero collector executions and zero original archive requests. The workflow put runner.temp in job-level env, which is outside GitHub's documented context availability. The exact provider error annotation was unavailable.

This current repair moves the four collector CUSTODY_DIR bindings into step env and binds the six upload paths directly inside step with. The original integer-millisecond collector, compact parser, selection, bounds, actions, held-copy barrier and original-body request limit remain byte-identical. The old failed branch is preserved; the current inert branch is research/41ada-profile-factored-numeric-correspondence-repair6-first-artifact-custody-context-repair. The new source needs independent delta review and a new Root reservation before activation. This is not a retry of an acquired original body; no body was requested by the zero-job run.
