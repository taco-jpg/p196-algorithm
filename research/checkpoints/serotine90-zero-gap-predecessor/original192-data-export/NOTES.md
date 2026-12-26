# Original192 selected raw DATA exporter

The isolated Python source and manual workflow are complete. Neither has been executed. No provider artifact or log request was made, no original bytes were acquired, and no ref or existing workflow was changed.

## Exact input and scope
Original run51879520723/job160395364662/attempt1 at584578508a163f051f00c79f41dcfe42854330e6 is pinned to artifact17885261653, exactly1,397,815,498 ZIP bytes and SHA256 e3cee3e363e509c4325924b84df736d2893ed31dd9d4030fc7b78f797d83e00d. The exact original collector4a4a6db316a567c6f2524a0f610c416c8f60e87d confirms the ten selected paths. Only the binding, live-ledger JSON and eight named runtime JSON/log records are exported.

The workflow contains a single fixed curl acquisition with zero retries. It is manually dispatched, rejects non-first run attempts, and serializes invocations. Root remains responsible for launching it once; the source does not claim an immutable cross-run single-use latch.

## Integrity and DATA-only boundary
The whole raw ZIP is authenticated before any member is opened. Every ZIP name, duplicate, path component, file type, encryption/compression flag and declared size is checked. All regular-member names and declared sizes must match the complete original binding. Only the ten selected DATA payloads are opened. No nested object, binary, source, script or package is extracted or executed. The program has no subprocess, dynamic import, compiler, replay, network or ref API.

The root binding's source/run/attempt must match the pinned producer. Only that binding is parsed, with arbitrary-precision Python integers and duplicate-key rejection. None of the selected original JSON/log records is reserialized. Every raw original byte, including whitespace, integer spelling, UTF8 and line endings, remains intact.

Each selected member is checked against its ZIP CRC/size and original binding bytes/SHA256. The binding itself is authenticated through the full ZIP checksum. The program does not claim separate byte hashing of unselected binary members; their containing ZIP is authenticated and their complete path/size inventory is checked.

## Bounded transport
Files up to8MiB are copied raw. Larger files are split into numbered raw chunks, each at most8MiB. Every part receives bytes/SHA256/computed-Git identities and an exact offset. The exporter rereads the saved parts, concatenates them in manifest order, and recomputes the whole original identity before publishing the DATA directory.

The provenance manifest records exact original archive/member identities, exporter source identity and current export-run context. Its status describes DATA export only. It never creates, upgrades or fabricates an original proof acceptance. Missing selected members remain explicit, preserve verified available DATA and cause exit2. Integrity or policy failures create a failed-closed manifest; unfinished staging remains outside the uploaded directory.

The whole ZIP is not uploaded again. The output artifact includes only selected-data, its raw/chunk files and provenance. Current source limits are64MiB for the binding parser,256MiB per selected member and512MiB total selected DATA, with100,000 ZIP entries and16GiB total declared expansion. These are fail-closed limits, not measurements of the unavailable original records. Individual transport files and the provenance manifest are capped at8MiB.

## Workflow
Only the exporter directory is checked out. The exact source Git blob, isolated GitHub-hosted Linux paths and8GiB free storage are required before the one acquisition. Credentials are not persisted; the token is scoped to the download step. Redirects remain HTTPS-only without trusted cross-host authorization forwarding.

Bounds are35 minutes for the job,900 seconds for the single download,600 wall/CPU seconds and2GiB virtual memory for data verification/export. A download failure still permits a compact failed-export provenance record. There is no Lean/toolchain installation, native build, official replay, canonical verifier or imported theorem audit.

## Author verification
55 pure-JavaScript source/metadata checks pass, including16 independent path-policy fixtures, eight chunk-size boundary fixtures and a raw large-integer/UTF8/CRLF reconstruction fixture. No Python parser or exporter execution is claimed; the future source-pinned workflow performs AST parsing before downloading. Complete two-file creation inverses preserve exact source bytes.

## Numeric consumer namespace check
The six qualified accepted Foundation API namespaces in283af were checked against exact8a865. No namespace correction was found. Strip independently completed its32-check consumer peer at6f3d8bb0138bc91598eb3353bf4581c846b5ca4d. That mathematical source remains native pending and is unrelated to this DATA exporter.
