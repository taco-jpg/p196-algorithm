# Qualified independent compact-decoder review

The frozen decoder at 92f0241de82585ca0a84ef4f6358eec040291677 passes this bounded component review. Audit independently read the complete codec and ran 219 functional checks plus 51 exact input-identity checks. Root's entire 79-record DATA report was reproduced byte-for-byte, including the complete historical manifest fixture and saved original binary round-trip. The candidate was not changed.

## Scope and concrete findings

The tests independently construct stored, fixed and dynamic DEFLATE streams. They exercise all literal byte values, all three code-length repeat forms, a legal one-symbol end code, no-distance literal data, overlapping length-258 copies at distances 1 and 2, and a cross-block distance-32768 copy. Reserved symbols, oversubscribed trees, missing end markers, bad repeats, impossible copies and output overflow are rejected.

The protocol tests use independent small gzip carriers and exact byte expectations. They check file/chunk/terminal joins, digests, fixed member bindings, modes, omitted evidence, path safety and prohibited acceptance/action claims. The exact nine-path expectation and current source/audit pins are in INPUT_SCHEMA.json.

## Required qualification

The decoder accepts a specific incomplete literal Huffman tree that zlib 1.3.1 rejects. The 60-byte fixture and its exact decoded one-byte identity are preserved in UNDERSUBSCRIBED_TREE_QUALIFICATION.json. Audit read the complete primary zlib inftrees.c file; its version, URL and byte identity are in INPUT_BINDINGS.json. No zlib code was executed.

This is not a claim of zlib-equivalent malformed-stream rejection. The retained fixture still enforces the fixed output length, CRC and configured byte limits; compressed and decoded identities remain checked by the projection protocol. An alternate encoding of the same raw byte has a distinct compressed identity. No effect on the current exporter-generated fixtures or byte-integrity checks was found. Root explicitly requested a qualified receipt without changing the frozen decoder.

The gzip profile requires one member with CM=8 and FLG=0. It intentionally rejects optional fields and concatenated members. Its 10 MiB log bound counts JavaScript UTF-16 code units; evidence frames and payload encodings use the expected ASCII protocol. The separate raw and compressed byte bounds remain 16 MiB and 4 MiB.

## Evidence boundaries

The real gzip fixture contains a complete 3,514-row manifest. Inflating that fixture is not inflation of the 3,514 archived payloads. The saved original51 object was read through its immutable Git file once and matched all 5,224,416 bytes, SHA256, Git blob SHA and CRC. Original artifact and log endpoints were not requested.

The decoder preserves the reported original-inner-archive binding. A projected subset cannot independently recompute that whole archive's digest. Archive custody, full native stages, exact imported audit interpretation and final admission remain separate.

The Python exporter and portable Node wrapper were not executed while the host was offline. Candidate workflow files were passive inputs to the retained author test suite only. This receipt does not approve workflow controls, live ownership, activation, Lean compilation or any mathematical claim. Original51 all-payload inflation remains pending.

## Reproduction

Use an already-saved original binary with the exact identity in INPUT_BINDINGS.json:

    node REPRODUCE_DECODER_REVIEW.cjs CANDIDATE_DIR EXISTING_SAVED_BINARY OUTPUT_DIR

The wrapper verifies all input bytes before evaluating the pinned DATA-only JavaScript. It reproduces both complete reports and requires byte-for-byte equality. It does not download an original, run project code or activate a workflow.

PREPARATION_HISTORY.json preserves reviewer-only report-serialization corrections and before-dispatch interruptions. None changed the frozen codec or any test outcome. Root owns final native admission. P196 remains UNDECIDED.
