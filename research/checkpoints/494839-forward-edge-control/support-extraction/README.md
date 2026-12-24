# Saved temporal tuple support extraction

Status: COMPUTATIONAL read-only extraction from the existing control. No propagation, graph enumeration, DFS, solver call, Lean compilation, or native-state mutation occurred.

Parent control: 6c6b931eeda04d97c9195586ec882d576fb1cd01.
Original model SHA256: f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58.
Both fixed06d4 snapshots retain their original independent240 rows 和 all24 window edges. Baselines are the strong unary Forward/full240-inner closures193957/182853, followed by the recorded temporal closures193930/182826. The live constructor query 和 earlier35434 snapshots are outside the measurement.

Each snapshot has1614 stored tuples,1239 compatible with its baseline masks,1227 compatible afterward. Exactly12 tuples newly lose mask compatibility. At each b in{0,80,160}, only edges b+48 和 b+49 have newly rejected tuples, two each. The full24-edge records retain table indices, original saved indices, coordinates, actual tuples 和 rejecting fields.

The direct absent-support explanation differs from newly lost tuples: X[b+50][2] values1 和5 already have no compatible tuple at edge b+50 BEFORE closure, although the separate unary domains retain them. Their only tuples lead respectively to [6,8,9] 和 [6,4,9], while the baseline already excludes X[b+51][2]=9. Applying that relational constraint exposes six direct coefficient deletions; the original physical closure contributes the remaining21 deletions, for27 overall. Edge50 has14 compatible tuples before 和 after; reporting only a tuple-count difference would miss the cause.

Formal source status: the actual temporal membership consumer PrefixWindowEdges (bc8f9824), Boolean adapter (cf8b6fa2), 和 their dependencies are preserved in aec82d955ca84f6a87cdc2b36b92d0f9ee6813ec. New consumers remain uncompiled pending the serialized dependency gate51552516458. These snapshot deletions are not unconditional Lean coefficient exclusions.

## Contents

- extract.py: read-only comparison of the saved table/masks.
- summary.json: counts 和 representative mechanisms.
- support-report.json.gz.b64: COMPLETE raw report, gzip then Base64.
- MANIFEST.json: hashes of the uncompressed report 和 extraction inputs.
- restore-report.py: exact hash-checked decoding.

P196 remains unresolved.
