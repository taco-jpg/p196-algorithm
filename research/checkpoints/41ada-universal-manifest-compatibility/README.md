# Universal state constraint manifest compatibility

This packet changes only the two current Universal manifests by adding the already supported `files` hash-map interface and a checked `integrity_binding`. Every original field remains byte-value equivalent, including historical pending status. Original snapshots are retained as `.before.txt` files.

The binding checker checks both snapshots against their original Git blob and SHA-256, the unchanged source and direct dependency, registry correspondence, two endpoints, and the existing accepted canonical receipt. No Lean source, proof, registry, accepted replay key, auditor or verifier is changed.

Run the binding checker from any repository location:

```sh
python research/checkpoints/41ada-universal-manifest-compatibility/verify-universal-manifest-binding.py
```

The focused fixture returned the supported `relative file hash map` schema for both manifests and verified all eight records with zero failures. Its generated result is retained, but the final tool completion output was lost during context compaction; no exit code is inferred for that call. The binding checker separately completed with exit code zero. These are focused checks, not a substitute for the unchanged full-repository checkpoint, preservation, catalog and reference gates before main publication.
