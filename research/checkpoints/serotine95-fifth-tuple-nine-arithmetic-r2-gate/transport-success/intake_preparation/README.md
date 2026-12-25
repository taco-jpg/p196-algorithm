# Bounded original Q9 byte checks

The core 和 fixed-case adapter process one raw part of at most2097152 bytes per call. Digest state is plain serializable data; it does not retain complete chunks. These files are preparatory integrity tools. They do not run Lean or decide mathematical acceptance.

Load the exact factories from streaming_digests.js 和 review_q9_chunk_integrity.js. Create D with makeStreamingDigests(), then A with makeQ9ChunkIntake(D). For the actual archive map, call A.begin("zip", map); for the actual selected-object map call A.begin("object", map). For each exact consecutive part, fetch only that part, decode its base64 to Uint8Array, call A.append(state, bytes), persist the compact state 和 returned part receipt, then release the part. After the last part, call A.finish(state). Do not fetch parts concurrently or print their bytes.

A.finish verifies exact whole SHA256 和 Git blob SHA1, plus the original object's CRC32. Its result explicitly leaves mathematical_acceptance null 和 original_archive_members_decompressed_by_this_helper false. Exact original source/type/receipt/axiom/dependency review remains a separate once-only intake obligation. LARGE_OBJECT_INTAKE_CONTRACT.json defines that boundary.

Synthetic checks:76 digest/state checks 和33 fixed-map/negative checks passed. The consolidated synthetic_integrity_tests.js records the exact reproducible fixture logic; its inputs are the preserved whole-buffer reference helpers 和 the new factories. No original artifact data was read. Actual Python transport self-tests are pending runner execution; their expected count is9accepted/39rejected.
