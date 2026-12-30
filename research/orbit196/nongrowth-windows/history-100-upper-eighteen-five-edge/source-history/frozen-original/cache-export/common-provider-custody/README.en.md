# Exact custody of the thirteen common F5 providers

This packet preserves the thirteen common accepted source/object/trace triples required by the checked actual196 U18 leaf. All39 bodies came unchanged from original A6 artifact17788453198, whose complete original ZIP had SHA256 `a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1`.

Each source, object and trace hash matches the exact corresponding entry of the already accepted F5 export receipt. The original A6 manifest, complete verification report, replay ledger and ledger binding are retained inside this selected archive. The current F5 export result, original byte check and common-provider restoration record are also included.

This is a newly packaged **selected transport archive**, not the original full A6 ZIP. Every included source/object/trace body is unchanged. It introduces no native invocation, proof repair, source rebind, or new acceptance claim.

## Permanent transport

The selected archive is7,580,512 bytes, SHA256 `f1066c4439cd10b934d9c5b3505a50ba5c7057895689378b1b24e6136fb710cd`. Its29 consecutive UTF-8 base64 carriers were individually uploaded and fetched back exactly. `MANIFEST.json` records every raw-range identity, carrier identity, archive member hash and original archive-member path.

Run:

```sh
python3 reassemble.py MANIFEST.json --root . --output selected-common-providers.tar.gz
```

The helper checks every carrier and decoded range, then the complete archive size and SHA256. It refuses to replace a different existing output. The exact member hashes are in `MANIFEST.json`; the unchanged module bodies are under `modules/P196/` in the archive.

`build_transport.py` records the actual packaging operation, including exact original ZIP validation, all39 source/object/trace SHA256 and Git identity checks, deterministic gzip/tar metadata, and a final full archive readback. The build script is preserved for provenance; restoring this packet does not require repackaging or a provider build.

## Complete99-provider recovery

The new theorem's `native/INPUT.json` binds all99 source/object pairs. The complete recovery split is:

| Accepted providers | Durable byte source |
| --- | --- |
|85 width-five export modules | Adjacent `../custody/MANIFEST.json` and its44 carriers reconstruct the unchanged original F5 export ZIP. Module triples are under `f5-accepted-export/modules/P196/`. |
|13 common modules | This packet's29 carriers reconstruct `selected-common-providers.tar.gz`; triples are under `modules/P196/`. |
|PrefixObstruction | Adjacent `../providers/PrefixObstruction.lean` and `PrefixObstruction.olean`, exact accepted raw bodies already anchored in de6cd87d. |

All restored module files must occupy one unified `P196/` import root, or have individual symlinks into that root. Separate search roots each containing partial `P196/` packages can shadow later roots. The exact new leaf source/object and audit are under `../../native/`; their accepted verification receipts are unchanged.

The checked compiler and checker identities remain in the native input manifest. This transport packet does not generate either executable or revalidate accepted providers.
