# Accepted inverse foundation 和 closing-history witness

Source commit: 7e870f0dc4cf1eee8ac11d472ad00a28699155e1.
P196 和 First228 existence remain unresolved. Main is unchanged.

The complete actual source/object pairs, both raw execution reports, exact commands, original successful 和 failed logs, stage receipts, imported axiom audits 和 input manifests are in accepted_run3.tar.gz. The archive contains86 members,1,028,439 bytes, SHA256 bc01252aec4d8673a5aeed0ad9d0822e324b0549a1f7a4ba1759d595f2491701. It was uploaded before a temporary local execution outage; access subsequently recovered without file loss.

## Actual accepted endpoints

| Module | Public endpoints | Source SHA256 | Object SHA256 |
|---|---:|---|---|
| P196.N228ClosingPair1816.Scalar | 4 | bff29c32bff0f514ec30b688a48df4e58fbd3554362fa1a8389c069ad2f4f545 | 2bc3ce2b53d21b04fa3ac7a8d8af49cc8d22c5ee62c1259f904bf2fd948cff01 |
| P196.N228ClosingPair1816.Core | 7 | 94e5edf216ebdf249b2484cd63f6ea989e2010440b07fa23809944c9fb5cab89 | e8f7c5c85437ce92f53ac0c647821ff59b45a541aed2797ff959694ab86c42d1 |
| P196.N228ClosingPair1816.ZeroNineSuffix.PhysicalWitness | 7 | 9a54c1e18ed487737ed050f2f40565cae840d8944c9b32ff7de40893fd46a1a4 | 2af5bfd086a226581f8ae789a3822c05620d5eb07e8b9b843282bc715f867e01 |

All three passed strict Lean4.19 compilation, official same-object kernel replay 和 imported axiom audits. Their axiom sets are subsets of propext, Classical.choice 和 Quot.sound. Accepted dependency compilations 和 replays were zero.

Scalar/Core were accepted by run51659256103, job159684167288. The whole run subsequently failed ThirdNine at its ambiguous Frame annotation; that failed module 和 its downstream targets are NOT accepted. Full original artifact17798815452 SHA256:61610c8c9c891a19afbb2d6e9a4d2f43a84eb8c20c0cbff3278f9921fb8dbe99.

PhysicalWitness was accepted by successful run51659256141, job159684167053. Full original artifact17797938576 SHA256:3c3255b112e0ad40172a2ba4a77bd0491f6475e436f39f8a534481b7e50638de. Endpoint closing_four_admits_1816090 proves a complete shared four-edge closing history returning [18,16,0,9,0,15,12,12,4]. It asserts no First228 cycle.

## Pending sources preserved in this checkpoint

The repaired ThirdNine source50de5d3b changes only its private Frame annotation 和 two unused private parameter names. ThirdNineExcluded2cb7245a qualifies three matching private Frame annotations before that module's first compile. Public propositions remain unchanged. Exact original sources, diagnostics, diffs 和 receipts are preserved under inverse-repairs; these archived drafts do not trigger another obsolete five-module execution.

The new source-only phase71 proof derives every predecessor of the exact saved u72 word to be candidate71=[12,13,10,3,11,14,0,0,12], then invokes its explicit rejection. The intended endpoints are phase71_predecessor_unique 和 no_phase71_predecessor. Sourceb39e8721c37c49653d45d0a68f48fa845eea4472772bebcdf7a3749c635f3ba2, qualified Candidate2861cff9c4138eb3e147f2a32d35317e570743c9ce9acc27d1b6addc7db629ff, complete argument 和 independent source review are included. Neither module is accepted yet. Their scope is this exact finite word, not the entire [18,16,0,9,0] cylinder.

The next inverse gate must reuse Scalar/Core's exact accepted objects 和 execute only the three remaining targets. The active forward split158 run51657699247 is unchanged. No accepted theorem is to be rebuilt or replayed.
