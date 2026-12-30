> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/decimal-high-tail-ports/README.md).

# Decimal high-tail predecessor evidence

This packet extends the [P9 predecessor discussion](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171067508). The files are inactive research inputs for review, outside the active import tree and endpoint registry.

## Earlier proof receipts

The [repaired O parent packet](https://github.com/taco-jpg/p196-algorithm/commit/04a7a794888b523d7ba4790f47d261ada66cb684) uses the second core attempt, source `0d2a5ad0`, object `2cbb238b`. The first source `4e47295e` failed and is excluded. The full imported type confirms that for positive seeds, age at least four, supplied canonical P and O and O width at least five, O starting with [10,0,2,0,y] for y in {9,17,18} forces P growth and P starting with [9,10,10,9,z]. The correspondence is 9 → 9, 17 → 7, 18 → 8. Only y=9 fixes the reflected P carry at boundary five to zero. The other two cases have low carry zero and a bounded reflected bit.

The [four-row packet](https://github.com/taco-jpg/p196-algorithm/commit/bb950adbcab2706cadb8cae1bf3e975bbe269db6) imports that successful pair and `P9GrowingQGrandparents`. Its canonical exclusion requires y=9 **and** Q growth. The six-column conclusion additionally requires the fifth Q coefficient to equal nine. The non-growth alternative of the Q classifier and the two high tails remain outside that result.

[PROVIDERS.json](PROVIDERS.json) records the read-back source, original full audits, logs, native receipts and transitive object identities. I compared the two public statements against the imported audit examples, the three successful stage exit codes, the recorded unchanged objects and the actual axiom outputs. This is independent scope and custody review. It gives no new execution credit for those proofs.

## Object recovery

The [historical archive](https://github.com/taco-jpg/p196-algorithm/tree/6b0e7e5b4f0f4bed32e8ac61626583a00f0920f5/reports/research/Serotine91EarlierFiveCuts/51701045075_1/actual-files) and [FastInverse carrier](https://github.com/taco-jpg/p196-algorithm/tree/d629649ae5c49a2f0ed2eaebaa4773f22ade3cbf/research/checkpoints/actual196-continuity/external) supply historical dependencies. The raw Git blob lookup for FastInverse originally returned HTTP 404. Match both the Git blob and the SHA-256 digest after unpacking. The exact 4.19.0 Foundation object is `63f80c5d3211e3835241337b7622593246519fb3`.

## Checked six-column separation

[HighTailSixth.lean.in](P196/Direct196Nongrowth/HighTailSixth.lean.in) proves `P196.Direct196Nongrowth.HighTailSixth.raw_high_tail_sixth`. Indices are zero based and the entries are mirrored decimal digit sums. This is a conditional four-row lemma. It uses admissible P, O and N of widths greater than five, actual growth bits 1, 1 and 0, the three supplied full bounded maps P→O→N→M and low carry N[4] equal to zero. For z=7 or 8 the fifth coefficients are P[4]=z, O[4]=M[4]=z+10 and N[4]=z+1. It does not assume that these rows occur at any specific age of 196.

| Tail | Sixth-column consequences |
| --- | --- |
| 17 | P[5] is neither 2 nor 11, O[5] differs from 9, N[5] lies in [9,16], and M[5] ≤ 13. |
| 18 | P[5] is 1 with low carry 6 and reflected carry 5 both zero, or 10 with both one. O[5]=9. Reflected O carry 5 equal to zero gives N[5]=8 and M[5] in {16,17}. Carry one gives N[5]=9 and M[5]=18. |

The nongrowing N→M equation fixes the reflected N carry at boundary five. This bounds N[5]. The growing O→N equation then tests O[5], using the bound z ≤ O[5] ≤ z+10 from P→O. The final step applies the P→O carry equations to the same sixth cell.

Strict Lean 4.19.0 [compilation](receipts/HighTailSixth/03.compile.json), official [kernel replay](receipts/HighTailSixth/03.replay.json) and [imported full type and axiom check](receipts/HighTailSixth/03.audit.json) all exited zero. Their times were 60.034, 40.328 and 1.999 seconds. The only axioms are propext, Classical.choice and Quot.sound. Earlier failed attempts 01 and 02 retain the original sources and logs. The proof needed explicit normalization of carry indices and the upper bound on O[5]. No provider was rebuilt.

The [source checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/d84ba6eba20cd452c70bd300f497f3e7cf5440b6) first saved the successful source as pending. The exact source blob is `b068ce685fec728257533d5dbf049b36874c4067`. The object blob is `d2f0c2973c5edc14bf7cb7fab7080ca5f042b5a2` and its SHA-256 is `c6bdbf44d832f0dfade795aae75829cbd6369d8285d5e8b2839f3410d28d8df8`. Concatenate the numbered .gz.part files in order, then decompress once.

For a fresh proof in a separate folder, restore the exact recorded Foundation input, copy the two .lean.in inputs as .lean, and put the pinned toolchain and official checker on PATH. The exact commands used are saved above. Equivalent relative commands follow.

```sh
export LEAN_PATH="$PWD"
export LEAN_NUM_THREADS=1
lean -j1 -DautoImplicit=false -DwarningAsError=true -DElab.async=false -o P196/Direct196Nongrowth/HighTailSixth.olean P196/Direct196Nongrowth/HighTailSixth.lean
lean4checker -v P196.Direct196Nongrowth.HighTailSixth
lean -j1 -DautoImplicit=false -DwarningAsError=true -DElab.async=false audit/HighTailSixthAudit.lean
```

The five-column suppliers and full downstream compositions have their own acceptance records. P196 remains unresolved.
