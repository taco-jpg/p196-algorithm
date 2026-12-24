# P196 checkpoint20: verified closing constraints

P196 remains **unresolved**. This checkpoint concerns the original eight-cell periodic-band right-cap model with positive `304*k` return periods. It supplies no decimal196 entry theorem or arbitrary-cap exclusion.

## Accepted results at this checkpoint

The ledger contains **97 distinct post-v13 mathematical modules,239 audited endpoint symbols,和261 durable source/object pairs**. Closing08 contributes five modules 和14 endpoint symbols. Each passed Lean4.19 strict compilation, official replay of the identical object, 和 an imported endpoint axiom audit. The two independent terminal bindings agree with the exact sources, objects, stage receipts, 和 axiom sets.

| Module | Endpoints | Mathematical contribution |
| --- | ---: | --- |
| [EightBulkClosingPrefix](accepted/P196/NeutralNineCap/EightBulkClosingPrefix.lean) |1| Actual prefix exit-carry constraint used by the final two edges. |
| [EightBulkClosingPair](accepted/P196/NeutralNineCap/EightBulkClosingPair.lean) |6| Root suffix `[x,1,1,4]` forces `x=0`; a suffix ending `[y,10,4]` forces `y>=6`. |
| [EightBulkClosingThirdTen](accepted/P196/NeutralNineCap/EightBulkClosingThirdTen.lean) |3| Root suffix `[x,10,1,4]` forces `x=9`, `13`, or `14`. |
| [EightBulkClosingTenAlphabet](accepted/P196/NeutralNineCap/EightBulkClosingTenAlphabet.lean) |2| Root suffix `[y,10,4]` forces `y=10`, `12`, or `14`, with an exact inverse closing relation. |
| [EightBulkClosingOddThird](accepted/P196/NeutralNineCap/EightBulkClosingOddThird.lean) |2| The actual closing pair bounds the preceding coefficient for the surviving small odd third-coefficient cases. |

These are coefficient suffixes in the stated model. All free-cap forms retain the complete fixed bulk in the actual prefix.

## Exact evidence

[Primary Closing08 binding](native_closing08/PRIMARY_TERMINAL_BINDING.json) 和 [independent secondary binding](native_closing08/SECONDARY_TERMINAL_BINDING.json) verify all271 packaged records,157 frozen control files,619 artifact-manifest files,506 inherited source/object files, five new objects,15 successful verification stages, 和14 endpoint axiom sets.

[The64-record portable subset](native_closing08/COMPLETE_PREFIX_PORTABLE.json) contains every newly accepted source/object pair 和 its original verification evidence. It is explicitly a subset. [The fragment manifest](native_closing08/INCREMENT_FRAGMENT_MANIFEST.json) reconstructs the complete29,493,102-byte original increment: concatenate its eight UTF-8 byte fragments in order without separators, then require SHA-256 `36f2bf26f11868d123179817b761126ca09dac73172506bec47a2e6b2776e9d8` before parsing. Every fragment was independently read back exactly.

The old Closing06 raw increment is also published in exact byte fragments under [native_closing06](native_closing06/). Closing07 completed no new proof. Both historical failures remain closed.

## Current proof work

Closing08 stopped at `EightBulkClosingThreeTail`: four `simp` steps did not match their local carry abbreviations. [The source repair](pending/P196/NeutralNineCap/EightBulkClosingThreeTail.lean) inserts exactly four definitionally equal `change` steps. [Its independent source review](repairs/CLOSING_THREE_TAIL_CARRY_REPAIR_REVIEW.json) preserves every theorem statement 和 other proof step; strict verification is pending. Closing09 is being prepared over the five reused Closing08 pairs, with nine remaining targets 和27 endpoints.

Hosted15 ran once at [51679880657](https://github.com/taco-jpg/p196-algorithm/actions/runs/51679880657). Its exact output reports six completed modules 和10 endpoints before a `rightFrameAtCut 0` normalization error in `EightBulkFifteenPredecessors`. Those six are awaiting the independent terminal bindings at this checkpoint, so they are **not included** in the accepted totals above. The original output is retained at commit `7fdec43b49e0d4769821782a9316d47140b8ad8f`; its full increment has SHA-256 `5ad0848d04afaea9a432d306e293326de854a514fc00952971a89f98be5842a1` 和15,984,063 bytes. Five analogous pending lambda sites have explicit frame/word conversion repairs prepared for review.

The current source catalog also records the reviewed NineTenZero dependency repair. It reuses the complete original Eighteen source lemma privately through already accepted dependencies. The lost interrupted Closing05 object remains unavailable; that old invocation is not rerun. Two-nine opening/closing refinements remain source-only. A review found an unavailable `word_length` name in three pending sources; their exact closed-phase replacements are being prepared. The exact nine-coefficient candidate is already rejected by accepted OpeningHead; its pending application certificate requires no new forward trace.

[SixteenTail proof note](notes/SIXTEEN_TAIL_PROOF.md) explains the already accepted phase5–9 prefix-carry contradiction. It adds no new ledger item.

## Recovery 和 history

[CURRENT_CHECKPOINT.json](CURRENT_CHECKPOINT.json) is the current factual ledger. [PENDING_SYMBOLIC_SOURCES.json](PENDING_SYMBOLIC_SOURCES.json) distinguishes accepted modules, reviewed sources, known source defects, 和 unverified drafts. The prior checkpoint19 files are preserved under `history/before_closing08_terminal/`.

The stable Library artifact is [P196_Neutral9_Native_Recovery_Checkpoint19.zip](https://chatgpt.com/library?file_id=libfile_07a92e6ceb748191a62030e0e23e60bb&account_id=personal). Version2 was confirmed saved with268 members; the next cumulative version preserves every member. The Library metadata is authoritative for its latest saved version. Recovery also requires the unchanged Library18 base, ID `libfile_2c1584dbee9c8191b868f6184119dac8`,version18,SHA-256 `4d44ef298014fef770b041b479df1942e58e309c3000b194296631f44a627bde`.

Width7 remains CLOSED UNKNOWN with no retry; native2315 remains unobserved; M8 remains UNKNOWN. No new scalar census or candidate trace is part of this checkpoint. Root alone activates new disjoint verification batches; accepted proofs are reused without rebuilding them. Main is unchanged.
