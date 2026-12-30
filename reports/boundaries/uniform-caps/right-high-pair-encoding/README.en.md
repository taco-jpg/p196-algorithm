> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECHighPairEncoding/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Complete high-pair Boolean consequences

`RightHighPairEncoding.lean.txt` contains 147 short necessary clauses for the accepted complete high-pair relation. It reuses the 399-entry physical support, including nine-valued source coefficients, and transfers every selected clause to the original `Right228` predicate with arbitrary rotation, all actual edges, and the closing edge.

The source preserves the width premise `j+2 <= length(R p)` and uses target column `j` for moving frames, `j+1` otherwise. The finite certificate is split into 19 first-coordinate rows. It proves necessity only; neither completeness of the selected CNF nor realizability of a complete cap is asserted.

## Actual acceptance

Source SHA-256: `7ba8b6a4a3b2a578d35b3c8fea18330a12df0e97f62edfc25f1d327073295214`.

Object SHA-256: `7ea29a015964a049b02d4f2a71d39c75ebc663f4444489f5b6c9fcec55b272bf`.

Original strict compile and official same-object replay both exited 0. The 104 accepted import pairs remained unchanged. Four endpoints passed the axiom audit: clause count and shape are axiom-free; the two implications use only `propext` and `Quot.sound`.

The original object was subsequently lost during an executor temporary-directory reset. A separately identified restoration rebuilt the identical accepted source under the unchanged strict gate, produced the exact same object hash, and passed official replay again. The restoration is recorded as zero new mathematical results. Its outputs were written directly into persistent workspace storage and then saved in Library.

## Retained object

[P196_RightHighPairEncoding_Verified_Objects_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_98aca61a79608191b8119cd921651611&account_id=personal), Library v0, 278556 bytes, SHA-256 `1079427369d37ec98e549fb691ec3e8416c842d8b011447216a6aa61af291f1a`.

`ORIGINAL_REPORT.json`, its target receipt and logs bind the first actual acceptance. `RESTORATION_REPORT.json` binds the exact-object restoration; `LIBRARY_RECEIPT.json` records verified retention. `FAILED01_REPORT.json`, `FAILED01_SOURCE.lean.txt`, and `FINITE_SPLIT_DERIVATION.json` preserve the preceding failed monolithic certificate. That failed source is not accepted.

No cap, First228 witness, seed196 result, or resolution of P196 is claimed. These clauses strengthen the existing full-228 search; successful finite verification does not settle that search.

## Canonical intake snapshot

The report source snapshots use the `.lean.txt` archival suffix. Their bytes and immutable original paths are recorded in `../UniformCapPairConstraints/integration_source_manifest.json`; failed variants remain unaccepted. The byte-identical accepted active sources are proposed under `lean/P196/UniformCapGluing/` in the separate four-module intake. Its canonical changed-closure gate and main publication remain pending; the actual standalone acceptance above is unchanged.
