# Permanent exact accepted169 recovery

All305 original closure modules /915 source, object, and Lake trace files are recoverable with their original accepted169 bytes. The official169 gate source is `faa137835c6a89f9df933621c4746b46d7e8a238`, run51604659277. Its unchanged native binding records169 selected modules. This recovery performs no proof execution.

## Archive mapping

| Origin | Exact original169 files supplied |
|---|---:|
| Existing durable accepted123 base | 777 |
| Existing history41 archive | 15 |
| Existing accepted137 delta | 27 |
| Existing r304 checkpoint archive | 60 |
| Existing NumericCarryCuts archive | 1 |
| Existing r20 source/object archive | 2 |
| New accepted169 delta | 33 |
| **Total** | **915** |

All819 accepted137 files are unchanged. All32 newly accepted object files already match bytes in durable checkpoints and are reused. The new delta contains no object file: it stores32 original Lake traces and the exact hosted NumericCarryCuts source.

The complete915-file locator table is `recovery_map.json`. Each entry includes the permanent archive, member name, original size, and SHA256. Archive entries identify immutable Git commits and paths. The previous137 map remains at commit `5f2e16bc0f1a3b957b30de243754992781855975`, SHA256 `0a05d2c44b486163293f4abea598c5a42aa18af939f361339109b5aded36baac`.

## Exact hosted source normalization

The original local NumericCarryCuts source has2747 bytes and SHA256 `8dbd6aec8804a2d21bbb13808b1284639a8060f8248c9a3fa52f5cc5ea3b3997`. Accepted169 uses2746 bytes and SHA256 `42e0e92af8edd49e92437ba339eb0111bea811a635a30c9fa1576477c545d17f`.

The byte comparison confirms exactly one final newline was removed, with every prior byte identical. The new delta contains the actual hosted source copied from the authenticated original169 archive. The older local source and its original receipt are left unchanged. The verifier also checks this relation directly against the permanent NumericCarryCuts archive. Root's normalization record is preserved in checkpoint `f4d79f40b43daf42120f8c4ea9f3328d7b1897cf`.

## New permanent payloads

| File | Bytes | SHA256 |
|---|---:|---|
| `accepted169_delta.zip` | 18571 | `c144c876745c8c10536fb23e034acbb6c6ed0966b65ad5925e47c7f8a8d44a11` |
| `original169_intake.zip` | 1076622 | `7b5762c671406b114431efe09e1616d54683b472ac3ac1fed64a955993254ef6` |
| `recovery_map.json` | See file | `2cd0fc49fbb8e912bb4e71a6b425deb2aa2a292b6c572ded9ffc91f197c41f37` |

The original intake ZIP is preserved unchanged from artifact17776024806, intake run51606578359/job159508090304. It contains the original manifest, report, native ledger, binding, project registry, toolchain, verification log, artifact metadata, and intake receipt.

| Original169 bytes | SHA256 |
|---|---|
| Manifest | `c055468d173aceaaf3edcf234117d5f473f1f94c51b5af8da3a719721f85fae0` |
| Native ledger | `c5fce3fb0cfbd085d2b30d9d7bab522751556b93546b016a162ab0cac7aba4e7` |
| Native binding | `7dca75bfde2104e8b42d32cbb907fbebc335a4470a4efe1350d164f61aca4c11` |
| Report | `94b2682ca0f97a14f6fdaca979a9c021fcdfbe84ce1abb9321a98ff171561bcc` |

The original dependency ZIP was authenticated as `a8dd057c3ac6bfea19f86baf1217ba3a70030bbbda8088d271560a89f7facfc1` before copying the33 missing members. Its60MB container is not duplicated here. Missing components: none.

## Read-only recovery verification

Download the permanent archives identified by the recovery map. Copy `archive_locations.example.json` and set its paths to those local ZIP files. Then run:

```sh
python3 verify_recovery.py \
  --map recovery_map.json \
  --archives archive_locations.json \
  --receipt recovery-verification.json
```

The verifier uses Python's standard library. It checks the exact archive hashes, the original915-file manifest, all915 file bytes, six original metadata files, the untouched native binding, and the one-byte source normalization. It neither invokes Lean nor restores objects into an active proof tree.

`verified_recovery_receipt.json` records the successful verification of these exact inputs. `build_recovery_delta.py` records the extraction procedure; `recovery_receipt.json` records its original results. Previous local proof receipts retain their original statuses: accepted169 authority comes from the unchanged official169 report and ledger.

No native ledger entries were inferred, synthesized, or modified.
