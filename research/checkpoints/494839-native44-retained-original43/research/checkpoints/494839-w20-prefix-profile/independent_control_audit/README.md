# Independent audit of the27-table frozen profile control

Status: PASS for the computational application and provenance checks. This is not a Lean proof of the JavaScript serializer/propagator and does not assert universal per-variable exclusions. The formal profile gate is separate.

## Independent replay

The audit reconstructs the width23/period240 model directly from the original pinned csp.js, row-support.js and fixture at35434c6bac9717442ae5c30a4f0a1375dd28b376. It restores the complete saved frontier with the unchanged original unpackFrontier/packFrontier routines and compares full serialization. It does not execute the producer CLI, a branching routine, DFS, SAT, or a new census.

All nine literal tables are independently parsed from PrefixWindow45.lean SHA5684a5c76d087e05b0360558995ef7513fd30d336543d925d82843249084ab9c. Checked table sizes at45 through53 are106,66,51,77,33,58,20,38,19. The arities are4 for45..48,3 for49..52 and2 at53. Applying offsets0/80/160 gives27 DISTINCT original rows and90 DISTINCT original X variables; each ID and name is checked against X[t][j]=23*t+j. No row or scalar carry is identified across laps.

The support calculation is implemented separately in audit.js, with explicit bit membership and per-value support reconstruction from the saved literal tuples. Every recorded active tuple, original/support/final mask, direct delta and intermediate array is compared. Unchanged propagateJoined is then replayed on cloned original baseline arrays. Its result, every physical delta, and both final28096-entry arrays match the completed control exactly.

## Results

Both frozen snapshots have153 removals across48 variables:96 X,33 U and24 V values. The increase beyond the independently frozen21-triple output is108 removals across42 variables:60 X,24 U and24 V. There is no new singleton or contradiction. The first table pass removes93 values, physical closure removes60, and the second table pass is unchanged.

Root final compact-array SHA256:
4a569b58d4677c972da470c42375b27ea5ab4571e7dfcb718296c114af38cd34

Cursor final compact-array SHA256:
83ceeef101ac23ae2c61c403b1d90d1483785527651b8106953a9da52df1bbe2

The entire saved frontier serialization is unchanged. Counters remain103 nodes,71 failures,19 frames,next5, with zero new decisions. All57 guarded source/input/output files retain their exact bytes. The control's original producer state and source files were never written.

## Artifacts

- audit.js: actual independent audit code, using existing original physical propagation only.
- audit-receipt.json: exact source pins, all27 row mappings, pass-by-pass comparisons, full output hashes, cursor and57-file preservation checks.
- root-verified-deltas.json and cursor-verified-deltas.json: independently reconstructed exact total and additional-to-triple deltas.
- MANIFEST.json: hashes of all audit artifacts, excluding itself.

The earlier control directory remains unchanged. Reproduction uses the same exact frozen source/input paths pinned in the receipt; a later producer cursor is not interchangeable.
