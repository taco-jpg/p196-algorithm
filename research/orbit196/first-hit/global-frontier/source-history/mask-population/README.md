> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/actual196-mask-population/README.md).

# The number of elevens at a possible overflowing hit

**Decimal196 remains open.** This is a checked, inactive review packet based on [main 24312e30](https://github.com/taco-jpg/p196-algorithm/commit/24312e308a8bac32b6d3105f1531c98e688690c3). It supplies a rejection test for a full word on the overflow branch of [the first-hit frontier](../../README.md). The test alone does not establish a palindrome, an earlier history, or reachability from 196.

## How to use the result

Let the ordinary orbit at time `t=s+N` have complete canonical digits `d` and width `L`. Suppose the preceding addition keeps width L, the next one grows, and its output at t+1 is a palindrome. The assumption that this is the *first* palindrome is unnecessary. The theorem [actual196_decoder](P196/Direct196Overflow/MaskDecoder.lean.txt) uses the actual canonical rows at t−1 and t and all N earlier rows at times s through t−1. It applies to either remaining overflow branch with these hypotheses.

* For each earlier row count **all** outgoing carries, including the final one, to obtain `c(j)`. The width of each earlier row is its own canonical width. Start C at zero and replace it by `2*C + c(j)` in chronological order. Retain `R = C mod 2^N`.
* Use `phase(s) = [7,5,1,2,4,8][s mod 6]`. For a candidate half-population H require `0 < 2H ≤ L`, and even H for even L. Require also `(11H + 9R) mod (9·2^N) = 2^N·phase(s)`. This is the executable Boolean `accepts s N R L H`.
* If `L ≤ 18·2^N`, this test accepts H **if and only if the full word** `columnSum d L` **contains exactly 2H elevens** under the stated hypotheses. The predicate `profile_accepts` stays necessary for every N and every width. In particular, N=0 needs no earlier counts. The test does not reconstruct the positions of the elevens.

## Proof and reuse

The namespace is `P196.Direct196Overflow.Population`. [MaskPopulation](P196/Direct196Overflow/MaskPopulation.lean.txt) uses the exact parity partition of [StrideCounts and CarryPartition](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry). Writing H for the number of fives, `profile_population` gives equally many sixes, exactly 2H elevens and even H at even width by reflection. The digit sum of the canonical row is 11H by `profile_mass`. The six-phase result `actual_population` gives H modulo 9 as 5 times the phase of t, and modulo 18 as 14 times that phase for even L.

[MaskDecoder](P196/Direct196Overflow/MaskDecoder.lean.txt) telescopes the existing digit sum identity in `window_balance` to give `11H + 9C = 2^N·digitSum(orbit 196 s)` for this profile. Reduction modulo `9·2^N` retains only the signature. `accepted_spacing` separates two different accepted values by at least `9·2^N`. The bound on L gives uniqueness since H is positive. `profile_decoder` consumes any complete Profile with its canonical d. `actual196_decoder` attaches the result to the literal ordinary rows without an externally supplied profile.

## Verification

The sources were compiled with Lean 4.19.0, checked with the default same-object lean4checker v4.19.0 and audited through separate imported `#check` and `#print axioms` commands. Only `propext`, `Classical.choice` and `Quot.sound` occur. The logs include the actual invocation, exit status, working directory, tool hashes, source and object hashes, and raw output. Successful compilation and replay produced empty stdout. The first attempt remains in [MaskPopulation-01](logs/MaskPopulation-01), including the unresolved parity indices and initial decimal recursion.

| Checked module | Source, object and tool hashes | Commands and original output | Imported endpoint audit |
| --- | --- | --- | --- |
| MaskPopulation | [hashes](logs/MaskPopulation-02/hashes.json) | [all stages](logs/MaskPopulation-02) | [5 theorems and 2 definitions](logs/MaskPopulation-02/audit.log) |
| MaskDecoder | [hashes](logs/MaskDecoder-01/hashes.json) | [all stages](logs/MaskDecoder-01) | [6 theorems and 4 definitions](logs/MaskDecoder-01/audit.log) |

The reused Foundation object has SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4` ([original blob](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/63f80c5d3211e3835241337b7622593246519fb3)). [The upstream packet](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry/P196/Direct196Overflow) supplies CarryPartition object SHA256 `2b7e33dc2cb2161ffb78927914325275522ee6bd2908d46a08a092a4a984e8a3` and StrideCounts object SHA256 `afc01c06cf8ef46fe5cfc91b48e496249fe320e84efc5e90b2316349f8e92d4e`. All three were imported unchanged. For reuse, decompress the two new .olean.xz files under P196/Direct196Overflow. For reproduction in a fresh directory use the frozen imports, restore the .lean.txt source and audit extensions, set LEAN_PATH to that directory, then follow compile.json, replay.json and audit.json in module order. The [gate script](gate.py.txt) records the original host layout and limits. This packet changes no active Lean import, registry, generated catalog, build or workflow. It awaits independent review and catalog intake.

## Exact populations at even and odd positions

[SignedPopulation](P196/Direct196Overflow/SignedPopulation.lean.txt) is checked. It adds [four public theorems and two definitions](logs/SignedPopulation-02/audit.log). The [first failed attempt](logs/SignedPopulation-01) and the [successful compile, kernel replay and imported audit](logs/SignedPopulation-02) are preserved. This stage uses the unchanged [six-row signed observation](https://github.com/taco-jpg/p196-algorithm/tree/bb4bb170ed3594390646eb7fd36839dc8b67f94e/research/checkpoints/canonical-alternating-121), with [source and object hashes](signed-imports.json). Place Alternating121.olean and CarryMemory.olean at the isolated root and their imports in the corresponding module paths.

At the same terminal clock t=s+N=r+6, r≥3, let O be the final value of the imported oddCell register using width parities and signed outgoing carry sums for those six prior rows. Let E and F count fives in d at even and odd positions, respectively, starting at the units column zero. Then H=E+F and O=11(E−F). The head forces E>0. Each parity contains exactly twice its share of fives in positions where the mask equals 11. The two observations can start at different times and must end at the same actual row.

For L≤18·2^N, `signed_decoder` proves that `splitAccepts` returns true for a proposed E,F iff the two actual populations of elevens are 2E,2F, conditional on the canonical d and its full Profile. The result holds at either width parity. The earlier inequality and spacing theorem supply uniqueness of H. The signed equation then fixes the split.

## Excluding the overflow alternative from scalar observations

[SignedRejection](P196/Direct196Overflow/SignedRejection.lean.txt) passed all three stages on its first attempt. The [actual output](logs/SignedRejection-01/audit.log) covers five theorems and two definitions. Compilation took about 510 seconds during contention on the shared host. The additional imports are pinned in [binary-imports.json](binary-imports.json) and come from [BinaryFrontier](https://github.com/taco-jpg/p196-algorithm/tree/1b1ab0a81b18da773300dfebfc8fc62e134833f5/research/checkpoints/direct196-overflow-binary-code) and [CanonicalGap](https://github.com/taco-jpg/p196-algorithm/tree/87a23d2c7ad99e94b36859b6b467bb1bcbb070e1/research/checkpoints/direct196-global-overflow-carry).

For any N and width L, `possible` scans the L/2+1 candidate totals from zero through floor(L/2). It needs only s, N, R, L and O. The exact split satisfies 22E=11H+O and 22F=11H−O. The proof `possible_iff` shows that the scan is equivalent to the existence of integer shares accepted by the two tests. The scalar example in the source shows why the extra test matters. It makes no claim about whether that example occurs on the orbit.

For the literal orbit at t=s+N=r+6, with r≥3 and the two actual prior windows, **if the scan fails, the next value is a palindrome iff every pair sum at t is at most nine**. The endpoint `rejected_iff_low` requires the canonical d at t, but no prior width, growth bits, profile, or palindrome premise. It uses the checked head-11 implication to recover the nongrowing parent when needed. It does not establish what happens at all future times.

## Pending positional refinements

**The two sources below are drafts only at this snapshot.** They are outside the build. The original [NumericDefect diagnostic](logs/NumericDefect-01/compile.log) remains intact. Its correction is awaiting verification. No successful execution is claimed for either draft.

[NumericDefect](P196/Direct196Overflow/NumericDefect.lean.txt) targets the positional identity `n + 11D = 605B`, with B the physical carry quotient from CanonicalGap and D the ordinary positional value of the indicator of nines in the parent pair-sum word. It reuses the [ParentMass](https://github.com/taco-jpg/p196-algorithm/tree/bab38dd226ae76a75ead595fb79f2003da3ea631/research/checkpoints/decimal-parent-mass) column_cost object SHA256 `28d333a023ec52379c965e2be3f57cbaac796a5e3776bd0338bb23bd1ee3f6ba`. [EvenSupport](P196/Direct196Overflow/EvenSupport.lean.txt) targets an additional base-100 divisibility test when F is zero. The original four checked modules use neither draft.
