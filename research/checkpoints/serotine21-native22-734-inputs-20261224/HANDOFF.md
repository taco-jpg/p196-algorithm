# Frozen734 transport for sole hosted executor22

The completed archive is `/tmp/p196-serotine21-hosted734-input/trace734_inputs.tar.xz`: **112122740 bytes**, SHA256 `e21f569ef22bcd89c4457555fcf19c58237ba42b2c09cc2d74b4df1f56948f54`. The target source 和 all99 accepted import pairs remain unchanged. This is input transport, with no new Lean acceptance.

| Item | SHA256 |
|---|---|
| Whole tar.xz | `e21f569ef22bcd89c4457555fcf19c58237ba42b2c09cc2d74b4df1f56948f54` |
| Original packet manifest | `35e27359877e0d50b90eafef25d2cba5cac638d93316b50bd25c28e884ec76dc` |
| Frozen expected-import map inside the archive | `5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3` |
| Target734 source | `430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771` |
| Relocated archive receipt | `ea1a9643def54346a8e4d28e0a735493c2be860a08bff2353e1064a10d519bc7` |
| Stream-integrity receipt | `a4d58bb65db1aa4d02a4007c8b10da59b87f83217ae2592c08298b05c42de72c` |
|4MiB range manifest | `a287a320582057ce93392dc9fb53b4a7bb7ef861b840e8308f547053ee14b5b4` |

## Exact archive contract

The archive contains656 logical members:655 original payload entries plus the root `packet_manifest.json`. Stream inspection independently matched all member hashes, sizes, deterministic metadata, 和 internal hardlink targets:580 regular members 和76 hardlinks. No object tree was extracted during preparation or inspection.

`packet_manifest.json["files"]` lists the655 payload entries. Its `modules` map supplies99 import source/object restore paths 和 hashes. Its `target` identifies the separate frozen source 和 `provenance/candidate_manifest.json`, whose734 endpoint names are preserved. Original path/stat fields describe the source environment; a hosted restore must validate bytes, not require the original inode/device numbers.

The layout is `lean/<module path>.lean` 和 `.olean`, `target/<module path>.lean`, 和 `provenance/`. The imported source/object set is complete for the frozen non-Std closure. Runtime 和 standard-library bytes remain separate providers. The packet contains no target object, fabricated `.trace`, fabricated acceptance ledger, or new mathematical acceptance. Genuine original receipts preserve historical acceptance credit 和 compiler-command qualifications.

## Publication parts

`parts_manifest.json` describes27 actual byte ranges of the completed archive, with fixed4194304-byte parts except the final3070836-byte range at offset109051904. Each range SHA256 was computed from the real completed file. Whole-file SHA256 was independently recomputed during this pass. No extra part files were materialized, no remote blob is claimed to exist, 和 no recompression occurred.

The declared relative names are `input_parts/trace734_inputs.part000.bin` through `part026.bin`. Parent/executor22 owns the repository prefix 和 actual materialization/upload. Ordered concatenation must reproduce the exact whole size 和 SHA256 above before restoration.

## Resource history

The original frozen manifest remains byte-identical, including its historical80MiB output-cap field. Parent explicitly authorized this relocated attempt under `/tmp` with an active128MiB cap 和64MiB free-space floor. The completed112122740-byte archive satisfies the active cap. `archive_receipt.json` 和 `transport_authorization.json` record both limits explicitly; the historical manifest was not edited to conceal the change.

The earlier workspace attempt stopped at its free-space floor 和 removed only its own incomplete archive. Its original receipt remains in the workspace. The temporary builder corrects the secondary prefix-digest diagnostic; it verifies a complete input digest only when that file streamed fully, preserving a genuine output-resource error on interruption.

Original accepted inputs were never rebuilt or replayed. The temporary builder performed no Lean/checker call or remote write. This packet is prepared solely for the existing hosted734 continuation assigned to researcher22.
