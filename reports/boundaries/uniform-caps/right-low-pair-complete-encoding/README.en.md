> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECLowPairCompleteEncoding/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Accepted complete local low-pair encoding

`RightLowPairCompleteEncoding` passed strict Lean 4.19 compilation and official replay of the same object. Its 127 clauses preserve the old 110-clause prefix and add 17 clauses / 89 literals. They are equivalent to the existing 741-triple `LowPairAllowed` relation over all 6,859 triples with a,q,y<19.

The actual `Right228` endpoint retains arbitrary rotation, low phases, source free cells j, j+1, moving target j versus stationary target j+1, all-row width≥j+2, and the actual 227→0 seam. Local completeness does not establish a returning cap, First228 witness, whole-cap exclusion, or P196 resolution. Canonical changed-closure integration is separate.

## Actual acceptance

Compilation returned 0 in 81.01370250999935s; official replay returned 0 in 90.86013510999874s. All 108 prior source/object pairs were unchanged, with 0 rebuilds. One CPU/thread, 8 GiB AS, 1200 CPU/wall seconds per command, strict warnings and the pinned official checker remained unchanged.

Four endpoints in `N76RightLowPairCompleteEncoding` were audited: `completionClauses_stats` and `completeClauses_length` are axiom-free; `completeClauses_iff` and `right228_low_completeCNF` use only `propext` and `Quot.sound`. Exact source `27dd43`, object `8bbc592b`, report `a2c8541c` and every native/log/dependency binding are in [the raw report](repair02/attempt02/TARGET_GATE_REPORT.json). [Independent actual review](ACTUAL_GATE_REVIEW.json) rehashed all 108 imports without another build.

## Preserved history

Initial `2fe9` compilation ended native −9 after 205.5936144520001s with empty diagnostics; cause unobserved, no accepted object/replay. The proof-only `27dd` repair replaced 19 large checks with 361 slices of 19 cases, preserving all clauses/statements. Its first attempt was lost when volatile executor output disappeared; no terminal result was recovered. The successful second attempt used identical proof inputs and controls with persistent output. Exact failures, loss receipt, source reviews and repair derivation remain preserved.

## Recovery

`P196_LowPair_Complete_Encoding_Accepted_000001.tar.gz`, Library `libfile_4c8fa0a410088191b8b5371bf16fafee` v0, contains 15,528,354 bytes; SHA256 `3cdc8a3b1cbe11ca194a27046b893045fa3b907f4ac08918e1b46ce86f31cfaa`. All 32 outer members and 216 nested dependency files were verified, as were gzip trailers, local xattrs and Library metadata. No remote full-byte redownload is claimed. The archive was saved before the final independent actual review; that review is retained here as an explicit matching addendum. [Recovery index](ACCEPTANCE_INDEX.json) and [archive receipt](ARCHIVE_RECEIPT.json) preserve exact member/origin identities.

All Lean snapshots use archival `.lean.txt` names; standalone input contracts use byte-identical `.json.txt` names. This report-only commit changes no active proof, policy, ref, main, model, or query.
