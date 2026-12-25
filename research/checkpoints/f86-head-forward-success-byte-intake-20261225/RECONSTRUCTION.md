# Lossless original-byte reconstruction

Use the existing P196_EVIDENCE_JSON protocol. The reader emits one file record, one or more contiguous chunk records, and a final complete record. Each file record binds its exact byte count, SHA256 and chunk count. Each chunk binds path, index, byte offset, byte count, SHA256 and base64. Empty files retain one zero-byte chunk.

Only complete data records from the original reader job's output qualify. Remove the provider timestamp prefix and a provider U+FEFF immediately before that timestamp when present; never alter the JSON payload or decoded bytes. Reject duplicate records, absent completion, mismatched paths, gaps, overlapping offsets, noncanonical base64, wrong chunk counts, any SHA256/size mismatch, or an unexpected file set. Reconstruct exactly the 22 paths listed by the complete record. Verify the full-file SHA256 after concatenation.

The two object files are binary payloads. Preserve their reconstructed raw bytes and the original archive-mode records. A Git blob created with base64 encoding must use precisely those verified bytes; its Git blob identity is a separate check from the original SHA256. No object is loaded or executed by reconstruction. No trace, kernel key, acceptance receipt, filesystem mode or object size is inferred from a filename.

The data-only audit report and archive inventory are derived read receipts. The original run, export manifest, import receipts, logs, source, audits, object files and provider records are returned byte-for-byte. The original complete carrier remains in the reader artifact, including members that are outside the bounded console scope. A failed or incomplete reader preserves its actual failure and the acquired carrier; it does not authorize a blind retry or new proof stage.
