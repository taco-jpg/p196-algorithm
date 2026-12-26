> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECHighPairCompleteEncoding/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Accepted complete local high-pair encoding

The standalone target `P196.UniformCapGluing.RightHighPairCompleteEncoding` passed strict Lean 4.19 compilation and official kernel replay of the same compiled object. Its **341 Boolean clauses are equivalent to the existing 399-triple high-pair relation on the full bounded domain (a,q,y<19)**. The list preserves the earlier 147 clauses and adds 194 completion clauses with 1,305 literals.

## Exact mathematical scope

`completeClauses_iff` proves both directions between `completeClauses.all (pairClause a q y)=true` and `HighPairAllowed a q y`, with explicit bounds on all three coefficients.

`right228_high_completeCNF` applies this local equivalence to an actual `Right228 R rotation`. It retains arbitrary natural-number rotation, actual high phases, source coefficients at free indices `j` and `j+1`, the target at `j` for moving phases or `j+1` otherwise, and the original width premise `∀ p : Fin 228, j+2≤(R p).length`. The full `Right228` premise retains the original 228-edge cycle including the closing edge; the local endpoint is asserted only at high phases.

This is local completeness for the stated projection. It does not establish a returning cap, a First228 witness, a whole-cap exclusion, seed-196 reachability, or a resolution of P196. The canonical changed-closure gate and main integration remain separate from this standalone acceptance.

## Actual verification

| Endpoint in `N76RightHighPairCompleteEncoding` | Axioms |
|---|---|
| `completionClauses_stats` | None |
| `completeClauses_length` | None |
| `completeClauses_iff` | `propext`, `Quot.sound` |
| `right228_high_completeCNF` | `propext`, `Quot.sound` |

Compilation returned native **0** in **1028.2754274800009 seconds**. Official replay returned native **0** in **656.5073469979998 seconds**. All 107 accepted source/object import pairs remained unchanged, with zero dependency rebuilds. Controls remained one CPU/thread, 8 GiB address space, 1200 CPU seconds and 1200 wall seconds per command, strict warnings, unchanged source rules, and the pinned official checker.

| Record | SHA-256 |
|---|---|
| Accepted source | `5e2f7334dbaa47256b1ae17fc9cc10d2ea10327e2c7d80fe147274ab5a498f9e` |
| Compiled and replayed object | `92b4e3afe7039f1c490049dee1a1fd21a8894aa5b39643bf4a23b9dbcf5c3a92` |
| Raw gate report | `d6c0ad67f9d979e31a1dd5b576d15985cd71c18256bbee387893bd38e478e4e5` |
| Input contract | `79a6b14e1f6a21f8d87dc519264b4d70017cc2e594cbdd89b578a82d007022bc` |
| Independent actual review | `712d65e0b6a32c3f3e9080601f7464739985014721d84f36f155db243e25cd73` |

The actual compiler/checker identities, log hashes, exact dependency pins and all four axiom inventories are in [TARGET_GATE_REPORT.json](TARGET_GATE_REPORT.json). [ACTUAL_GATE_REVIEW.json](ACTUAL_GATE_REVIEW.json) independently binds those observed outcomes.

## Preserved failure and repair

The initial source `d5f4f50f…` ended with native **−9** after **71.50627815199914 seconds**, with empty diagnostics, no accepted object and no replay. Its cause is unobserved. The exact source, report, log, input contract and reviews remain under [history/initial](history/initial).

The accepted repair changes only private certificate granularity: 19 checks of 361 triples became 361 checks of 19 triples. All 6,859 bounded triples remain covered; the 341-clause list, public statements, imported proof chain and resource controls are unchanged. The derivation and independent source/input review are retained. A separate pre-launch storage refusal is preserved as history.

## Exact object/evidence recovery

The verified checkpoint is **P196_HighPair_Complete_Encoding_Accepted_000001.tar.gz**, Library `libfile_2bfbaa45c84081918ce53558e1292cfa`, version 0. Its 15,566,520 bytes have SHA-256 `b57f1f3650159a1d4a055eaa798222669f82a31e282434aa36683ace06998185`.

The archive contains 24 deduplicated outer members, the accepted object, raw native evidence, failed history, and one exact dependency carrier containing 214 source/object files for the 107 imports. Every outer member and nested dependency member was read back and hash-checked; the complete gzip streams were checked. Returned Library identity/version xattrs and server metadata were verified. No remote full-byte redownload is claimed. [ARCHIVE_RECEIPT.json](ARCHIVE_RECEIPT.json), [ACCEPTANCE_INDEX.json](ACCEPTANCE_INDEX.json), and [LIBRARY_METADATA_VERIFIED.json](LIBRARY_METADATA_VERIFIED.json) provide member/origin bindings.

All Lean source snapshots use archival `.lean.txt` names; standalone input contracts retain their exact bytes under `.json.txt` names. This report-only commit adds no active Lean module, changes no verification policy, mutates no branch/main ref, and invokes no compiler or solver.
