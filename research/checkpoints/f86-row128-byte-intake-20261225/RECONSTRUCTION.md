# Exact lossless reconstruction

The reader emits exactly 33 files, with 24,576-byte chunks, original SHA256/byte pins, contiguous indexes 和 one final complete index. Maximum decoded console evidence is 16 MiB. Reuse reconstruct_tagged.js; its only changes from the reviewed R92 reconstructor are 45→33 files 和 8→16 MiB. Provider-log handling strips only an optional U+FEFF immediately before a GitHub timestamp, then that timestamp prefix. It never changes encoded source bytes.

ARCHIVE_INVENTORY.json 和 the complete original before/after inventories remain in the output artifact. The original checked_source.bundle is emitted as a JSON envelope containing its exact base64 bytes, size 和 SHA256; no Git import or bundle execution is performed. Its bounded raw read is 4 MiB.

A missing chunk, duplicate key, wrong count, noncanonical base64, hash/size mismatch, absent completion record, or reader failure is fatal. Do not reconstruct missing evidence, silently truncate output, or claim acceptance from partial output.
