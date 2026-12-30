# Exact retained output references

A file beginning `P196 exact-data-reference v1` is a compact reference to an exact duplicate recorded output, not a raw data stream. Its original path, mode, Git blob, SHA-256 and length are retained in its record and the preservation ledger. Open the named canonical output for ordinary reading. To restore the original bytes at a fresh external path (for example in an isolated historical run directory), use:

```sh
python3 -B tools/restore_exact_data_reference.py PATH_TO_REFERENCE --output /tmp/exact-original-output
```

The restoration tool checks exact identity before writing and refuses to overwrite the repository or an existing destination. It does not reconstruct missing mathematical data or claim a fresh computation. Only duplicate recorded outputs with no live input consumer were converted; independently generated wire/band records and active raw inputs are unchanged. The published source commit in each reference preserves the exact historical path in Git.
