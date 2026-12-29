# First hosted attempt: restoration size mismatch

The exact saved diagnostics show restoration entered once, source installation never entered, and Lean compilation never entered. The complete runtime-controls record pins checkout_payload_index.json at 5,741 bytes and restore_inputs.py at 24,169 bytes.

The restoration source nevertheless sets CHECKOUT_INDEX_BYTES = 5744. Its first operation inside bind_checkout_inputs calls checked() with that size, so the size predicate fails before artifact downloading. The generic exception wrapper omitted the original message; the exact frozen source and recorded file size identify this deterministic defect.

The 28,044-byte mathematical source has not yet received its first actual Lean compilation. No mathematical failure or success is inferred. Preserve this failed run. A distinct successor scope must correct the size constant and bind all current controls before compiling the same source.
