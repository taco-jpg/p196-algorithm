# Original Gate05 data observer

This isolated workflow reads the three original artifacts from run 51735868677, attempt 1, source 9528d93c33b84ddd2aa530549b8cb0affbced801. It invokes the unchanged independently reviewed observer once per fresh data job. It installs no Lean runtime and calls no compiler, kernel checker, endpoint audit, project controller, bootstrap, hydrator or proof-stage utility.

The observer and this wrapper have acceptance delta 0. Original failed master records, partial files, unknown objects and complete persisted prefixes remain separate. Any later admission requires independent review and the root's explicit acceptance.

Each hosted job makes a new data retrieval of its same immutable original artifact. The corridor's earlier successful Library save and incomplete post-save local check remain recorded. No original proof workflow is redispatched or retried.

The new artifact preserves the exact downloaded original ZIP, metadata, observer stdout and all observer output bytes. Git reports omit inherited source/object member bytes as specified by the unchanged observer. Every report record has an exact hash and byte count. Records above 4 MiB use ordered 2 MiB text chunks: concatenate the manifest's parts, verify each part and the encoded binding, base64-decode, verify the compressed binding, zlib-decompress, and verify the original record binding. The resulting record is byte-for-byte identical; this transport makes no mathematical claim.

The source was prepared remotely while the native environment was offline. No local AST run, observer execution, artifact validation, hydration or proof execution is claimed by preparation. The hosted workflow performs its own frozen-file and AST checks before the data reader.
