# Optional exact leaf object export

This unexecuted helper reads the already downloaded artifact17779893923. It does not download, invoke Lean, replay an object, or activate a job. It is separate from the frozen accepted222 inventory.

After validating the entire ZIP digest/size, the accepted leaf object digest/size, and the exact successful proof receipt, it prints exactly one object as58 numbered base64 chunks. The total base64 payload is117,260 characters for87,944 object bytes. The BEGIN record gives the object/source/receipt pins; the END record repeats the object SHA256. Extra ZIP entries are never printed.

Optional invocation within the parent-owned inventory job, after the existing ZIP is available:

```sh
python3 research/checkpoints/ffba-left-tail-verified52/accepted222-object-export-20261224/export_leaf_object.py "$RUNNER_TEMP/p196_exact222_downloads/17779893923.zip"
```

Concatenate only the third field of the ordered OBJECT_BASE64_PART lines. Decode it and require87,944 bytes with SHA25607a36abecb455f9dcb1eaa09a91b4a9a0678aa5b542e6afe92ca1ef57b4d59d2 before any archival or later use.

The original receipt is preserved here without claiming whole-workflow success: the proof stages passed, while later repository maintenance failed.
