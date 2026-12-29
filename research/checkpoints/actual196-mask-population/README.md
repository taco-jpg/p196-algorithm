# The number of elevens at a possible overflowing hit

**Decimal196 remains open.** This is a checked, inactive review packet based on [main 24312e30](https://github.com/taco-jpg/p196-algorithm/commit/24312e308a8bac32b6d3105f1531c98e688690c3). It supplies a rejection test for a full word on the overflow branch of [the first-hit frontier](../serotine11-first-hit/README.md). The test alone does not establish a palindrome, an earlier history, or reachability from 196.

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
