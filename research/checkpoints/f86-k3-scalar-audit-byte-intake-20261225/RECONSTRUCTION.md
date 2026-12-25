# Lossless log reconstruction

Select only lines containing the exact prefix `P196_EVIDENCE_JSON ` followed immediately by a JSON object. Ignore shell-script echo lines that do not parse as such records. Require exactly one final `kind=complete` record and no `kind=failure` record for a successful transcript.

For each file, require one `kind=file` header. Match its path, total byte count, SHA256, and chunk count against the final complete index. Require every chunk index exactly once and offsets equal `index * 24576`. Decode each chunk's base64 as bytes, check its byte count and SHA256, and concatenate chunks in index order. Check the resulting full byte count and SHA256. Reject missing, duplicate, conflicting, or unexpected paths/chunks.

The complete index and `AUDIT_REPORT.json` bind the exact selected original bodies. UTF-8 decoding happens only after byte verification. Binary object bytes are retained in the hosted output artifact; their complete hash/size is in the report. No mathematical/native command is required for reconstruction.
