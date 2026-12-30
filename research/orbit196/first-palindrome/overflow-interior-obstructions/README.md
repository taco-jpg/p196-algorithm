> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/overflow-interior-rank/README.md).

# Interior obstructions for decimal 196

P196 remains open. This is an inactive Lean 4.19 checkpoint based on main `24312e308a8bac32b6d3105f1531c98e688690c3`. It proves an exclusion at arbitrary word length, index and distance between the bounding zero pairs. It does not exclude all possible overflow first hits.

## The all-width test

Let p and d be canonical decimal digits of the actual orbit of 196 at t−1 and t, both of width L, with t ≥ 2. Suppose the first of these additions has final carry 0, the next has final carry 1, and the value at t+1 is palindromic. Set q to the complete reflected digit sums of p, with the least significant digit at index 0.

[ActualInterior](P196/Direct196Overflow/ActualInterior.lean.txt) proves `actual196_paired`. For any indices a+1 < j < b with b+1 < L, if

* q(a) = q(a+1) = q(b) = q(b+1) = 0, and
* q(j) = 9,

then some k ≠ j with a+1 < k < b also has q(k) = 9. The theorem excludes **exactly one 9** in this interval. It does not assert even parity of the number of nines. The same proof applies to any positive orbit with a supplied Profile at positive age via `orbit_paired`. No avoidance of earlier palindromes is required.

This uses the identical earlier row supplied in the remaining overflow A and B alternatives in main's [FirstHitReduction](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/FirstHitReduction.lean.txt). The two bounding zero pairs are extra local conditions, not guaranteed by either alternative.

## Proof and dependencies

All new declarations are in `P196.Direct196Overflow.Interior`. The argument uses the existing [full-row Profile](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry) and [binary decoder](https://github.com/taco-jpg/p196-algorithm/commit/6841863081ef26ca2a00bcbd75fe730a79d83881).

1. [InteriorTrace](P196/Direct196Overflow/InteriorTrace.lean.txt) handles a growing earlier r of width W. The exact state records both oriented carries and the delayed reflected output. Emission of 15,9 leaves delay ≤ 5, so another 15 cannot follow. The separate `growing_no_0515_nines_15` excludes 0,5,15 followed by any number of 9s and a final 15. After the opening triple the state must be (low, reflected, delay) = (0,1,0) and each 9 keeps that state. Both statements hold at any offset with the last index below W.
2. [InteriorParity](P196/Direct196Overflow/InteriorParity.lean.txt) handles a nongrowing earlier r. At cut i, compare equality of r’s low and reflected carries with equality of the consecutive ports c(i), c(i+1) of q. A pair of zero sums in q forces these two equalities to agree. Every non-nine symbol preserves agreement in both directions. A 9 reached in agreement breaks it. An interval with only one 9 cannot end in agreement.
3. [ActualInterior](P196/Direct196Overflow/ActualInterior.lean.txt) uses the decoded port triples. A 9 surrounded by non-nines must lie in 15,9,15. This closes the growing branch. `image_paired` combines both widths. `physical_image` supplies the actual earlier row at its genuine canonical width and `actual196_paired` uses the supplied p and d without choosing another representative.

## Sharpness at unbounded widths

[InteriorFamily](P196/Direct196Overflow/InteriorFamily.lean.txt) consumes [BinaryEmbedding.factor_realization](https://github.com/taco-jpg/p196-algorithm/tree/4042e0ea190d9470201d4530478916e248465f96/research/checkpoints/direct196-overflow-binary-code). The earlier modules come from the [checked both-width exclusion](https://github.com/taco-jpg/p196-algorithm/commit/d82c4106ab0cb7315323303b425b0a659e0bc90c).

For **every natural k**, `first_two_without_ancestor` gives a positive n of width 2k+32 with carry clock 0,1 and first palindrome exactly at step two. Its complete pair-sum word has no admissible earlier image at any width. No positive m has step m = n. That same pair-sum word cannot occur at any time on the literal orbit of 196, even with another digit decomposition.

The proof embeds the port factor 00001110000 extended with k further zeros. Columns 5 to 13 of the resulting q are 0,0,5,15,9,15,5,0,0. The odd sum 5 rules out an initially palindromic number. The 15 rules out a palindrome at the first nongrowing addition. The unique 9 between zero pairs then rules out every earlier image. The general theorem `separated_factor` allows any binary factor satisfying the existing Factor predicate and containing the decoded block at any valid offset. These explicit first hits belong to other starting values.

## Reproduction and records

Use Lean 4.19.0 and official lean4checker `e11f65c651edd58d68ba260015d2bfde5102cd7f`. Put the exact imported objects in the same P196 search root. The successful compile JSON files record all object SHA256 values, tool identities, argument arrays and actual times. The original providers were reused without any new build of old proofs. The independent [proof of the single-row converse](https://github.com/taco-jpg/p196-algorithm/pull/521) is a companion, not an earlier-ancestry claim.

Each new source and its imported audit has a .txt suffix outside the active Lean build. Strip that final suffix in a private directory containing the donor modules. Set LEAN_PATH to that directory with the Lean 4.19 bin directory first on PATH. For each module in order run the following commands with its name substituted for M.

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/Direct196Overflow/M.olean P196/Direct196Overflow/M.lean
lean4checker P196.Direct196Overflow.M
lean -D Elab.async=false -D warningAsError=true -j1 MAudit.lean
```

| Module | Final logs | Compile / replay / audit seconds | Audited endpoints |
| --- | --- | --- | --- |
| InteriorTrace | [03](logs/InteriorTrace-03) | 8.294 / 5.523 / 1.096 | 4 |
| InteriorParity | [03](logs/InteriorParity-03) | 62.038 / 13.142 / 1.883 | 5 |
| ActualInterior | [01](logs/ActualInterior-01) | 3.599 / 2.688 / 1.794 | 6 |
| InteriorFamily | [01](logs/InteriorFamily-01) | 479.438 / 24.006 / 5.564 | 7 |

All final commands exited zero. Only propext, Classical.choice and Quot.sound were reported, with the exact subsets recorded per endpoint in audit.log. The xz files are the exact compiled objects checked by the official replay. The unsuccessful earlier attempts in logs and the initial draft in pending are historical only. The checkpoint is separate from the active source registry. Catalog reconciliation and the complete repository audit are integration tasks.

The [initial changed-only check](verification/changed-inactive-initial.log) ran `python3 tools/verify.py --changed 24312e308a8bac32b6d3105f1531c98e688690c3` with the pinned toolchain. It checked the 7,422 registered files and selected zero changed active Lean modules. It gives no proof credit for these inactive files. Their explicit command records are in logs. There is no full repository gate or catalog integration claim.
