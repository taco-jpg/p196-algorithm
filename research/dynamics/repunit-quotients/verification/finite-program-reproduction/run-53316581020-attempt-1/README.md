# Repunit quotient finite-program reproduction

This directory preserves the exact nine original verification archives from run 53316581020, attempt 1. The run executed the fixed 81 programs selected from source commit `715574b4fc60ddd4c4eb40a845a3272badf7abaf`. Every original program byte, finite domain, assertion, historical comparison 和 completion observer remained selected.

| Retained domain | Complete count |
| --- | ---: |
| Original programs | 81 |
| Original per-batch cases | 360 |
| Historical parsed-receipt comparisons | 9 |
| Completion observers | 3 |
| Original stdout/stderr program streams | 162 |
| Complete process receipts | 189 |
| Regular evidence members | 684 |

## Exact byte recovery

[ARCHIVES.json](ARCHIVES.json) describes 18 canonical base64 carriers. Their 7,100,078 bytes decode to the original 5,325,038 compressed ZIP bytes without recompression, extraction, normalization or omitted members. Every carrier was stored as an immutable Git blob 和 fully read back. The manifest records each carrier, decoded slice 和 original ZIP identity.

[restore_archives.py](restore_archives.py) verifies every carrier, then reconstructs each complete original byte sequence. It performs no network request, archive extraction or program execution.

Verify all retained bytes:

```sh
python3 -I -B restore_archives.py ARCHIVES.json
```

Write the nine verified originals to a new directory:

```sh
python3 -I -B restore_archives.py ARCHIVES.json --output /tmp/repunit81-original-zips
```

The output directory must be absent. A malformed carrier, duplicate JSON key, unexpected path, byte-bound violation, incomplete slice sequence or identity mismatch is refused.

## Runtime correspondence

[CUSTODY.json](CUSTODY.json) records the separate complete semantic custody result. Its source package pins all literal validators, actual tests, complete ZIP indexes 和 process receipts. The closure contains 5,049 source/actual/current-subtree joins 和 12 typed refusal cases; the actual local validator suites completed all 78 cases. Root's connector receipt retains exactly one acquisition for each original archive. No HTTP acquisition journal or signed-redirect count is inferred from that connector boundary.

The source123 correspondence proves the selected repunit subtree was identical to source120 at commit `f26e0eaea05fd05248d1d419d7f5080089a63d7f`. Adding this verification directory changes the containing subtree identity. A later current-source claim must therefore retain the exact old-to-new native inverse 和 unchanged selected program/receipt memberships; it must not repeat the old subtree hash as if no files were added.

All ten original logs 和 nine selected archive endpoints are closed. The aggregate archive was not selected or acquired. The withdrawn 18-state claim remains withdrawn. This record supplies the fixed finite-program runtime/custody evidence; broader Lean verification, formatting, publication 和 main-branch acceptance remain separate.
