# Lossless post-sealing evidence frames

Read only completed job-log lines containing the exact `P196_EVIDENCE_JSON ` marker. Provider timestamp prefixes may contain U+FEFF; remove only that transport prefix, never any byte inside a base64 field. Do not evaluate any projected source, audit, object, or JSON member.

Require one whole-file record per present expected path. Validate chunk indices, offsets, sizes and SHA256, join chunks in numeric order, then validate the complete byte count and SHA256 from the file record. Preserve CRC32 and original_zip_mode as original ZIP metadata. A repeated, missing, conflicting, or out-of-order chunk is a reconstruction failure, not permission to infer bytes.

The complete record binds the sealed original inner ZIP SHA256/size, all14 expected paths, present files and explicit missing files. A missing object on compile failure stays missing. A present partial object has no acceptance without the original successful stage receipts. The original export manifest is separately hashed before sealing, avoiding a self-hash cycle.

Maximum projected bytes are16MiB total; chunk size is24,576 bytes. Binary .olean files are base64 bytes and must never pass through UTF-8 decoding. No runtime restoration or proof execution is required to reconstruct these frames.

The original completed artifact remains the evidence authority. A projection_error, absent complete record, malformed frame, failed checksum, or exceeded bound is recorded explicitly; it does not rewrite the original native result. Root owns any later accepted-object publication or new gate.
