# Lossless original evidence reconstruction

The reader emits lines beginning exactly with P196_EVIDENCE_JSON. A file header binds path, bytes, SHA256 and chunk count. Each following chunk binds its index, offset, exact bytes, SHA256 and canonical base64. Chunks are at most 24,576 bytes. The final record binds all 45 headers and explicitly records zero native proof processes, zero reader network requests, one original connector acquisition and one additional hosted read.

reconstruct_tagged.js preserves the successful Scalar reconstruction logic byte-for-byte except for the required file count, 21 to 45. It accepts only the known provider timestamp prefix, optionally preceded by one U+FEFF character immediately before that timestamp. It does not strip or rewrite encoded payload bytes. Duplicate, absent, out-of-order or corrupt records fail; every chunk and full body is hashed and every UTF-8 body round-trips exactly. The total decoded body limit remains 8MiB.

The script is a source artifact and has not been run for R92. After the original reader completes, its authenticated completed job log may be supplied to reconstruct(log) in the existing Cloud JS environment. Preserve the complete original job log and reconstruction result. Object bytes are not emitted as text; they remain in the output artifact and original ZIP.
