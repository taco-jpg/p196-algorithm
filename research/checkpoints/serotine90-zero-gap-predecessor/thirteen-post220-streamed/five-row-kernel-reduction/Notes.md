# Original233 FiveRow decision-mode mitigation

## Verdict

Source-only checks pass. The selected candidate is `0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b`. It is uncompiled, and this packet does not establish that the change resolves the observed stack overflow.

## Exact original failure

The once-acquired original job log `ccc1de6b1db7b57d34e051d4bbefb4621ed7d06b` records a successful source-rules stage followed by the first provisional command:

```
lake build P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates
```

The observed stderr is exactly:

```
Stack overflow detected. Aborting.
error: Lean exited with code 134
```

Lake and the outer wrapper returned 1. The recorded build stage lasted 1,087 seconds, from 09:31:35 to 09:49:42 UTC. No timeout exit 124 was observed. No declaration, tactic location, or elaborator/kernel/compiler subphase was identified.

The full 27,592-byte stage log is retained by the original artifact under `streamed-build/01.log`, Git identity `5da43f542e85a1924446f48883cf3dff209c01e5`; the saved job log exposes only the 7,980-character replacement-decoded tail. This agent has not acquired the stage-log member or original archive. No earlier diagnostic is reconstructed.

## Exact source change

The original source is `a1e3f417cfde612cce04f7634c3698af9a5e6f7c`, 5,762,498 UTF-8 bytes. The candidate is 5,857,106 bytes. Two literal stages change 11,826 tactic sites:

1. 11,824 `<;> decide` sites become `<;> decide +kernel`.
2. Two `:= by decide` sites become `:= by decide +kernel`.

All four term-level `decide` filters remain exact. All 6,959 declaration names and kinds, 2,971 data/checker declarations, 3,988 theorem headers, and the complete selected certificate proof remain exact. The selected public theorem remains closed with twelve complete conjuncts. Its full imported example and axiom print are unchanged at `95a38870d99ab7111ad6e7916c0df86fbb3ce60c`.

No `+native`, `native_decide`, custom axiom, proof hole, new finite enumeration, or resource change is introduced. The existing maxRecDepth, heartbeat, 8 GiB memory, serial build, 1,790-second shared build budget, and 1,800-second outer limit remain unchanged.

## Source-grounded rationale and limit

Exact Lean 4.19 primary source is retained in the author fixture:

- `src/Init/Tactics.lean`, Git `9e6cd0481e279cbe64487714c4302317c99cc463`.
- `src/Lean/Elab/Tactic/ElabTerm.lean`, Git `a599dfc05b00e42c63ecd7398eb9a39140a891c0`.

The ordinary default tactic first reduces its decision in the elaborator and then the kernel checks it. The documented `+kernel` route instead checks and caches the same decision proof through `mkAuxLemma`. The separate native branch is not selected. This can avoid the default duplicate reduction, but it does not prove which subphase overflowed, nor that direct kernel checking will fit the existing limit.

A proposed noncomputable-section approach was rejected after reading the official compiler path: section mode alone does not suppress compilation. No such source variant is selected or presented as a fix.

Independent static declaration evidence `49c8ca4f2e3d45c66970a97ff77f97f35f98f257` finds maximum named-tree depth 11, eight literal nodes per tree declaration, and local parenthesis depth four in both this source and successful DoubleGrowth source `dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338`. The FiveRow file has the larger decision workload. These measurements do not locate a runtime hotspot.

## Stopped-stage and custody scope

The original collector recorded 19,995 copied payloads, zero custody errors, and 61 missing paths: all 56 products for eight pending modules plus five final receipts. The five reused seven-product sets are absent from the missing list. This is an original inventory statement; this review has not read their binaries or performed a final timestamp comparison.

The live ledger identity remains the saved 6,535-byte Git blob `4e6549d572829c80184a6505df0ac37a6a87938a`. The later seven provisional builds, canonical verifier, thirteen official FIRST replays, and twenty full imported audits remain pending. Lake cache notices are not counted as official replay acceptance.

## Exact inverse and reproduction

The whole-source inverse is `c8588e20e5166f38adc5b96f976763ecd13e01c5`, 11,932,025 bytes. The part manifest `4276e25a9d41f9a9d6240503d9d51224bd5ce621` lists eight contiguous lossless raw UTF-8 slices below 8 MiB each. Reassemble the raw slices directly before parsing; do not reserialize JSON to claim the original identity.

The executable author check is pure JavaScript. Materialize its fixture and the eight raw inverse strings in manifest order, then call `verifyOriginal233KernelMitigation(fixture, inverseParts)`. It validates every positional forward/inverse stage, all declaration preservation, the complete audit type, original log stage and missing-product partition, and the pinned Lean decision-mode interface. It executes no Lean, Python, compiler, provider, archive, ref operation, or census.

The source-only result has 70 passing checks. Compilation and native acceptance remain unclaimed. Root owns any future selection, source-pin integration, native run, and original evidence collection.
