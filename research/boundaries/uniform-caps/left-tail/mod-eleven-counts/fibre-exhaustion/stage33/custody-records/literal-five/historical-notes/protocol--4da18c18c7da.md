# Five exact accepted-object transports

This is a static bundle of five independent ACTIVATE-only transports. No original proof, compiler, checker, source-entry or original proof-log endpoint is invoked. Root alone reviews, freezes, publishes, activates and collects the new transport endpoints.

## Original custody and modes

- P196.OriginalCountObserver.StageThirtyThreeCompactMachine: original run 53239932694, job 164872573057, head 37a1ec4ff444c08d17ef7d57bc133cc1adae4824; artifact 18441727857; raw object 538e700aa62086d02cbd3d68e96ed128590be978, 8129304 bytes. Mode BOUNDED_ZLIB_GIT, payload identity and chunk count remain unknown until the actual transport.
- P196.OriginalCountObserver.StageThirtyThreeCompactExecution: original run 53239932694, job 164872573057, head 37a1ec4ff444c08d17ef7d57bc133cc1adae4824; artifact 18442177805; raw object 90ec0a9ae824ac4625e510634f7fbc6b885a7342, 10203248 bytes. Mode BOUNDED_ZLIB_GIT, payload identity and chunk count remain unknown until the actual transport.
- P196.OriginalCountObserver.StageThirtyThreePrefixFamily: original run 53239932694, job 164872573057, head 37a1ec4ff444c08d17ef7d57bc133cc1adae4824; artifact 18441754995; raw object b757542b09cf6aeca249396fb512bad7c1613cf8, 887168 bytes. Mode RAW_GIT, exactly 55 raw chunks.
- P196.VerticalStack.LiteralCore: original run 53240536665, job 164874528145, head 9b67b50cac66529433a2293480151857408c2508; artifact 18441698757; raw object edef351bc86d66d9b128b886d93e5b17212686c1, 657472 bytes. Mode RAW_GIT, exactly 41 raw chunks.
- P196.VerticalStack.LiteralInitialTerminalGeometry: original run 53240536665, job 164874528145, head 9b67b50cac66529433a2293480151857408c2508; artifact 18442816551; raw object b1cd6b26606af2a3a2bf80320c053240f400185f, 394272 bytes. Mode RAW_GIT, exactly 25 raw chunks.

The three small objects use successful raw controller 9258576 and its original successful transport receipt 9fb12949. The two larger objects use successful bounded-zlib controller 47e79006 and receipt 67b5c794. Every function, both classes and all request, archive, denial and resource guards are byte-literal to the corresponding successful basis. Only the exact parameter block changes. In the zlib output settings, maximum_decoded_bytes is the exact raw object size plus one; the existing 4 MiB payload cap remains unchanged.

## Freeze and activate

For each selected transport, Root substitutes only manifest.status = ROOT_FROZEN_FOR_ONE_TRANSPORT and manifest.distinct_root_review = the complete exact review identity. Every other manifest field remains literal. Publish the indexed transport.py, frozen MANIFEST.json and corresponding workflow as inert static files. ACTIVATE.template.json is not executable authority.

Create one separate ACTIVATE-only commit for each transport, with the actual current static parent, exact frozen-manifest identity, max_attempts = 1, read_original_artifact_once = true and the exact object identity. Do not batch additional files into that activation commit. The existing controller verifies the sole added ACTIVATE.json, original push/attempt1 and exact repository/head.

Each transport permits at most four GET requests, one signed redirect, no request retries, 20-second HTTP calls, 180-second wall time, 60 CPU seconds and 512 MiB address space. Authorization is stripped before the signed artifact redirect. The raw basis retains a 4 MiB tar cap, 16 members and at most64 chunks; the zlib basis retains a16 MiB tar cap,16 members and at most256 chunks. Every chunk is16384 bytes except the final remainder. No request, process, archive, payload or chunk limit was raised.

## Collect and reconstruct exactly once

After an actual new transport job is terminal, Root reads that new original job-log endpoint once and preserves the complete returned text before any decoding. Do not reopen any original proof-job endpoint. Keep the five logs separate, indexed by their actual new run/job/head.

Parse only complete JSON frames after the literal P196_EXACT_OBJECT_TRANSPORT prefix. Require one begin, one receipt, one complete, and no stop frame. Raw schema is P196_EXACT_OBJECT_TRANSPORT_FRAME_V1; zlib schema is P196_EXACT_OBJECT_ZLIB_TRANSPORT_FRAME_V1. Require the expected exact object and the actual frozen manifest/controller/original artifact in the complete receipt.

For chunks, require consecutive unique indices, exact offsets, lengths, per-chunk SHA256 and valid canonical base64. Decode each chunk individually before concatenating bytes: independently padded base64 strings must not simply be concatenated. Use byte-based SHA256 and Git-blob hashing; do not pass arbitrary object bytes through a UTF-8 text hash helper.

RAW_GIT: require the reconstructed bytes, SHA256 and Git identity to equal the original accepted object. Verify the receipt and complete-frame identity. Root may then create the raw Git blob using base64 and attach the exact object_member path beneath this transport prefix.

BOUNDED_ZLIB_GIT: reconstruct the compressed payload, verify its complete identity and its4 MiB cap, and verify the unique descriptor's full bytes/identity. The descriptor must bind the original object, compressed identity, zlib algorithm, payload_path, original full PASS receipt and Root adoption. The successful transport already checks raw decompression roundtrip with exact expected length plus one, eof, empty unused_data/unconsumed_tail and exact raw SHA256/Git identity. A later provider copy must repeat those bounded raw checks. Root publishes the compressed bytes and descriptor, not an invented raw Git availability claim.

After attachment, perform a complete supported base64 readback at the exact immutable commit/path and independently compare every decoded byte/hash. Seal separate physical readback and reconstruction records. Proof qualification remains the original three-gate receipt/adoption; transport does not add proof credit.

## Expected output placements

- stage_machine: research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01/object/538e700aa62086d02cbd3d68e96ed128590be978.olean.zlib and research/checkpoints/original196-stage33-compact-machine-object-once-zlib-transport01/object/StageThirtyThreeCompactMachine.carrier.json
- stage_execution: research/checkpoints/original196-stage33-compact-execution-object-once-zlib-transport01/object/90ec0a9ae824ac4625e510634f7fbc6b885a7342.olean.zlib and research/checkpoints/original196-stage33-compact-execution-object-once-zlib-transport01/object/StageThirtyThreeCompactExecution.carrier.json
- stage_prefix: research/checkpoints/original196-stage33-prefix-family-object-once-transport01/object/P196/OriginalCountObserver/StageThirtyThreePrefixFamily.olean
- literal_core: research/checkpoints/original196-literal-core-object-once-transport01/object/P196/VerticalStack/LiteralCore.olean
- literal_geometry: research/checkpoints/original196-literal-initial-terminal-geometry-object-once-transport01/object/P196/VerticalStack/LiteralInitialTerminalGeometry.olean

Before the actual transports, no payload, descriptor, physical-readback identity, new run/job/head or successful recovery is asserted.
