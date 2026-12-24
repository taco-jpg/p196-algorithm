# Exact734 archive-tail recovery

The complete compressed stream was rebuilt from all655 frozen payload members 和 the unchanged root packet manifest. It matches the original archive exactly:112122740 bytes, SHA256 `e21f569ef22bcd89c4457555fcf19c58237ba42b2c09cc2d74b4df1f56948f54`. All27 original part hashes match.

Only missing parts24–26 were materialized locally. Their total size is11459444 bytes. No full local archive was created. Concatenating the24 remote parts at commit `2c50d0d368a82095fe7a96c9b2ba7464508cbe81` with these three files reproduces the pinned archive.

| Part | Bytes | SHA256 | Git blob SHA1 |
|---|---:|---|---|
| 24 | 4194304 | `062205f99da6058d43b0676d627fb8b5db3cf4c9f19a8b0adcb1608389e7b8af` | `a92abac522ee1eda78fe1c15d62261e7fb969dd6` |
| 25 | 4194304 | `f6f0bafff3cdeb7b8b934040ab1cdb25e8711f0643d9aaf26a5e6dd288bb700b` | `6453f84010139314b1806e4285a8a5373b032c80` |
| 26 | 3070836 | `6d814579526b6838c6d0d05713d57b03fe61d8db7846964e863f5e58cfcc3dc0` | `5d5265967856f0119ca03599600021c9c7454e49` |

Actual files are under `recovered_parts/`. `tail_upload_manifest.json` gives absolute paths 和 exact remote-relative names. Its SHA256 is `e737cc862b66eedc689ac9040d20fa6abcfffa819526264a9a3cbbca831d6749`.

Complete-stream receipt: `tail_v2_recovery_receipt.json`, SHA256 `5b124e5ca9cc15f1faf25655454f38a4996906a424cd7c343a074fcb363ec176`. The first stopped attempt is preserved in `first_tail_attempt_diagnosis.json`:57 inputs changed only ctime, with all content hashes unchanged. Recovery retained stable device/inode/size/mtime checks 和 every pinned byte digest.

The original packet manifest35e27359, original archived builder e9628ad2, 和 old workspace failure receipt5655a79a remain unchanged. Original reconstructed historical receipts also retain their recorded hashes.

No Lean/compiler/checker invocation, imported proof replay, runtime extraction, remote write, or new mathematical acceptance occurred. The target734 source remains430dd036; its sole hosted executor is researcher22.
