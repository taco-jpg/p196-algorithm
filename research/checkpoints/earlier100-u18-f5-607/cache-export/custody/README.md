# Exact original F5 export artifact custody

This packet preserves the unchanged22,444,452-byte ZIP from Actions run52459136697, artifact18118788073. Its SHA256 is `e06620dd2bac283ccae5da84c06003248ddea8501e78ade11f8ea7a7d13d0d09`.

The44 numbered carriers contain UTF-8 base64 text. Each is an encoding of a consecutive original byte range; no ZIP content was regenerated or rewritten. Every carrier was uploaded as an immutable Git blob and fetched back in full, with exact text equality and the expected Git identity. The manifest records the original and carrier sizes, offsets and hashes. Concatenate the individually decoded byte ranges in order to recover the original ZIP exactly.

After anchoring `MANIFEST.json`, `reassemble.py` and all44 chunks at the paths listed in the manifest, run:

```sh
python3 reassemble.py MANIFEST.json --root . --output original-export-artifact.zip
```

The helper verifies each carrier and raw range, then the full original length and SHA256. It refuses to replace a different existing output. The helper is transport code, not a Lean verifier; existing accepted-source/object/ledger validation belongs to607's original export and downloaded-byte review. This custody operation invoked no Lean compiler, Lake, checker, accepted-provider rebuild, controller, workflow or native gate.

Publisher630 supplied only blobs and their exact readbacks.607 owns anchoring these bodies on its already-existing publication lane. No competing tree, commit or ref was created for this handoff.
