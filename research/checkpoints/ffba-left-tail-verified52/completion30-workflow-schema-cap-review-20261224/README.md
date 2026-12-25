# Completion30 narrow independent review

Current candidate: c8b9592144f780b995c81e1e61b0ab654cc830a5.

This packet preserves a cloud V8 text/data review only. Native Python, YAML runtime, intake and proof execution remain pending. Tail owns the separate full controller peer review.

validate_narrow.js defines validateCompletion30Narrow(input, hashes). The hashes object supplies sha256 and utf8 from integrity_sha256.js. input_manifest.json records all exact Git blob IDs, SHA256 pins and byte counts required to reconstruct the input object. Current/predecessor blob maps become plain UTF8 text maps; manifest/registry/core remain UTF8 strings. The remaining fields are parsed from the named local JSON snapshots. Preserve reconstruction_order and serialize with JSON.stringify(input,null,2)+newline to reproduce the expanded-input hash. All referenced blobs were freshly fetched or matched by exact current Git identity during this review; the full expanded input also remains in tool storage.

The initial large create_tree request returned an internal tool error without a commit or ref mutation. This compact packet references existing immutable candidate bytes instead of duplicating them. The original c9 array/count and adapter-filename defects remain preserved in c9 ancestry and the review.
