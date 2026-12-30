> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/ordinary-temporal-carry/README.md).

# Reversed carries of the ordinary decimal orbit

The archived sources and audits use .lean.txt to stay outside the catalog. Restore each .lean suffix in a private verification directory first. This isolated checkpoint is outside the active Lean build. It has no entry in the registry and makes no claim of a P196 solution.

## Row identity

For a positive integer x, write y = step x and z = step y. Form the ordinary pair sums of x at canonical width L. Let c_i be the incoming carry at column i, starting with c_0 = 0, and let g = c_L. Read c_0 through c_(L+g−1) in that order as a decimal numeral R, with c_0 the most significant digit. This convention includes c_L exactly when the addition grows.

The identity z + 99 R = (2 + 9 g)y holds without parity, width, hit, or history restrictions. Evaluate the first normalization in reverse order. Each carry contributes two neighboring powers of ten, which cancel down to 99 times its reversed place value. The growth case requires the extra units digit c_L after reversal.

* [Row.lean](P196/TemporalCarry/Row.lean.txt) gives `two_step`, `two_step_of_representation` and `orbit_row` in namespace `P196.TemporalCarry`.
* [RowAudit.lean](RowAudit.lean.txt) type-checks the exported statements and prints the axioms of the imported object. The three dependency lists contain only `propext` and `Quot.sound`.
* Exact build and replay receipts are in [logs/Row-01](logs/Row-01), with the imported audit in [logs/Row-02](logs/Row-02). All three commands exited 0. The source hash is `9a03793c43ffd526a7305cb34e9f34a317fcf13e890a191434fa3abbc781eaac` and the original object hash is `c2ec29c861c01ab0bbcb0681bfeb9d1762cf5cf97cadcda3b3a901f3dae6c3b9` (SHA-256). The xz transport preserves the checked bytes.

## Inputs and commands

The source base is `24312e308a8bac32b6d3105f1531c98e688690c3`. This uses the unchanged `lean/P196/Foundations/LychrelDigitSums.lean`, Git blob `8a865176625283648a8a20dd2411ed77670eb0a2`, SHA-256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. The existing object was reused read-only with SHA-256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. The local harness [gate.py](gate.py) pins Lean 4.19.0 and the checker by hash. Each command JSON records its original paths, exit code, elapsed seconds and SHA-256 values. With the checker on PATH, LEAN_PATH set to this directory, and the existing Foundation object available under P196/Foundations, the equivalent commands for each module NAME are

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/TemporalCarry/NAME.olean P196/TemporalCarry/NAME.lean
lean4checker P196.TemporalCarry.NAME
lean -D Elab.async=false -D warningAsError=true -j1 NAMEAudit.lean
```

This checks only the new modules and their imported endpoints. Repository-wide publication gates and main integration are separate.

## Arbitrary windows

[Window.lean](P196/TemporalCarry/Window.lean.txt) uses the ordinary row lemma and the existing unbounded width bounds. Write u for the number of stable widths in the N observed steps and v for the number of growths. Set T₀ = 0 and Tᵢ₊₁ = (2+9gᵢ)Tᵢ + Rᵢ. Then

    x(N+1) + 99 T_N = 2^u 11^v x(1).

Consequently a streaming calculation from the single pair (2+9gᵢ, Rᵢ mod M) at each clock recovers x(N+1) mod M whenever M divides 2^u 11^v. No initial value enters the calculation. For M = 2^a 11^b the uniform bounds are N ≥ 2a + 2 when a is positive and N ≥ 4b + 1 when b is positive. The bounds follow directly from the established width potentials and integrality. In particular `decode196` uses the N rows beginning at any clock s to recover the residue at s+N+1 modulo 22^k when N ≥ 4k+1. Neither the width nor the growth pattern is fixed in advance.

The [eight imported endpoint checks](WindowAudit.lean.txt) passed. See [original compile and replay](logs/Window-01) and [original axiom audit](logs/Window-02). The only dependencies are subsets of `propext`, `Classical.choice`, `Quot.sound`. The source SHA-256 is `fbc076c11ceccc34b988fa3a34872cdf221c8e4fcf6f4afb06db8e784f3a4443`, with object SHA-256 `07e3b74bdc924e3cd334ed989258ab6b8465ffaa24bef1bdaeee4ddbf70e25ea`. Compile in the order Row, Window. The original Row checkpoint is `19408900cdc248b5138bd97c76dac102623e3109`.

## Uniqueness of the entire growing-hit mask

[Mask.lean](P196/TemporalCarry/Mask.lean.txt) proves that for width L and 2k ≥ L, one k-bit observation from the preceding N ≥ 2k+2 steps fixes every pair sum at a growing palindrome hit. Use the rolling state T reduced modulo 2^k. For a proposed symmetric word f of width L with coefficients 0 or 11, the test `Fits` checks whether its ordinary positional value agrees with −99 T modulo 2^k. The observation ends before the terminal source is added to its reversal.

* `prefix_injective` recovers the first k active coefficients without symmetry. After removing each matching place, division by two leaves an odd multiplier, which preserves the parity distinction between 0 and 11.
* `mask_injective` and `fits_unique` extend uniqueness to the full width by reflection.
* `growing_fits` imposes the test on any positive canonical trajectory using the accepted growing-palindrome equivalence. `growing_unique` compares any two such hits, possibly with different seeds, starting widths and lengths of observed history. Equal final input widths and equal k-bit keys force equal entire pair-sum words and equal hit integers. This does not assert equality of the digits inside each source pair, or existence of a hit.

[Imported types](MaskAudit.lean.txt), [compile and replay receipts](logs/Mask-01), and [axiom audit](logs/Mask-02) cover all five endpoints. Only the standard three permitted axioms occur. Mask imports Window from `ab4ae7ce315fe2ef7b4a8052447310b5dd7c2a98`. The SHA-256 values are `1bbeaef7824b1c1dca7e00aa55339d6a747a09f6eceee185feb31779e342271b` (source) and `466c92a5911bae513cbe15f5eb33f466c9dfaf4db211b5d4d3e33a81d732d98f` (object).

## Direct recovery

[Recover.lean](P196/TemporalCarry/Recover.lean.txt) implements deterministic recovery from the k-bit key r. Starting with p = 0, choose coefficient 0 if p + 99r is divisible by 2^(i+1) and 11 otherwise. Append the chosen coefficient at place 10^i, update p, and continue for the first half. Reflect those coefficients for the second half. The implementation is total on arbitrary keys. Its soundness assertion applies to masks that pass `Fits`. No candidate search is used.

The original failed divisibility rewrites and their source are preserved in [Recover-01](logs/Recover-01). The fixed [compile and kernel replay](logs/Recover-02) and [imported audit](logs/Recover-03) all returned 0. [Four endpoint contracts](RecoverAudit.lean.txt) include `growing_recover`, which recovers the entire pair-sum word and the ordinary hit integer from the previous carry observations. The largest axiom set is the three permitted axioms. Recover imports Mask from `4a0c4668071219fd9c39c1c44c284bdc12c6b2ad`. SHA-256 values are `92e2ad26e2e52bdad8cea7581ff4674608f59ae2c0e491f880c1ad6655b2fd25` (source) and `f5500b1cff7926cee0d3ddb25177cfaec99e32014c6f8e1366a16d46774a1088` (object).

## A direct 196 rejection

[Actual.lean](P196/TemporalCarry/Actual.lean.txt) takes the width L at time t and the previous 2k+2 rows, where k = ⌈L/2⌉. The accepted finite exclusion and width upper bound guarantee that every possible growing hit at t+1 has this many earlier rows. From the key r, test that the recovered outer coefficient is 11, the middle is zero at odd widths, and the whole recovered coefficient sum modulo 9 equals twice the digit-sum phase at t, reduced modulo 9.

* `actual196_recover` and `all196` tie the entire recovered mask and the ordinary hit integer to the actual orbit. The latter supplies the preceding physical window and allows every canonical representation of its start.
* `reject196` has no hit or growth premise. Failure of the arithmetic test excludes a growing palindrome at t+1. The non-growing branch remains separate.
* The only additional input is MaskPopulation from [PR 526](https://github.com/taco-jpg/p196-algorithm/tree/040154817dc83a3d8d1bab8aac8eced7cdca7fe3/research/checkpoints/actual196-mask-population). Its inherited CarryPartition and StrideCounts come from [PR 511](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry). [provider.py](provider.py) binds the exact original source and object hashes. The existing objects were used read-only.

[Compile and kernel replay](logs/Actual-01) and [imported audit](logs/Actual-02) passed for [four contracts](ActualAudit.lean.txt), each with `propext`, `Classical.choice`, and `Quot.sound`. Original compile time under high contention was 507.82 seconds, replay 30.34 seconds. The source SHA-256 is `9d6479c8b991875b6eb185f71f925ec12a05aa3e55faf9a66b2338ebaaec0483` and the object SHA-256 is `8f08167a1bf5072c8538b0776102548cb8050859a07fd11f10f04bd3d1685a20`. The imported audit was launched with a shared advisory lock via [queued_gate.py](queued_gate.py). Compile in order Row, Window, Mask, Recover, Actual.

## Unverified additions

[Physical](P196/TemporalCarry/Physical.lean.txt) targets the exact growing-hit test using BinaryMask from [PR 521](https://github.com/taco-jpg/p196-algorithm/tree/4042e0ea190d9470201d4530478916e248465f96/research/checkpoints/direct196-overflow-binary-code). [Probe](P196/TemporalCarry/Probe.lean.txt) targets the restriction to k+1 high carry positions per earlier row, with out-of-range entries clamped to the initial zero. Both are pending serialized verification. Neither draft contributes to the 24 checked endpoint count.
