# Accepted-record binary format

File results/accepted-five-column-records.bin contains16 header bytes followed by3,072 records of14 bytes.

- Bytes0..7: ASCII P196F5V1.
- Bytes8..11: record count, unsigned little-endian32-bit.
- Bytes12..15: record stride14, unsigned little-endian32-bit.
- Each record: unsigned little-endian32-bit ID, then ten unsigned8-bit fifth coefficients y0..y9.

ID=((saved_path_index*19+initial_fifth)*512+new_boundary_code). IDs are strictly increasing. saved_path_index selects the unchanged PREPARED_INPUTS.json record. The nine new cuts are (new_boundary_code >> t)&1 for t=0..8. The old fourth coordinates 和 old cuts remain in that exact original record.

All accepted bytes are genuine output of the one stored evaluator invocation. No compression is used; the full stream is43,024 bytes. The saved-output validator documents decoding 和 full recurrence checking.
