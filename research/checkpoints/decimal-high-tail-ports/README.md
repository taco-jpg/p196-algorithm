# Decimal high-tail predecessor evidence

This packet extends the [P9 predecessor discussion](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8171067508). The files are inactive research inputs for review, outside the active import tree and endpoint registry.

## Earlier proof receipts

The [repaired O parent packet](https://github.com/taco-jpg/p196-algorithm/commit/04a7a794888b523d7ba4790f47d261ada66cb684) uses the second core attempt, source `0d2a5ad0`, object `2cbb238b`. The first source `4e47295e` failed and is excluded. The full imported type confirms that for positive seeds, age at least four, supplied canonical P and O and O width at least five, O starting with [10,0,2,0,y] for y in {9,17,18} forces P growth and P starting with [9,10,10,9,z]. The correspondence is 9 → 9, 17 → 7, 18 → 8. Only y=9 fixes the reflected P carry at boundary five to zero. The other two cases have low carry zero and a bounded reflected bit.

The [four-row packet](https://github.com/taco-jpg/p196-algorithm/commit/bb950adbcab2706cadb8cae1bf3e975bbe269db6) imports that successful pair and `P9GrowingQGrandparents`. Its canonical exclusion requires y=9 **and** Q growth. The six-column conclusion additionally requires the fifth Q coefficient to equal nine. The non-growth alternative of the Q classifier and the two high tails remain outside that result.

[PROVIDERS.json](PROVIDERS.json) records the read-back source, original full audits, logs, native receipts and transitive object identities. I compared the two public statements against the imported audit examples, the three successful stage exit codes, the recorded unchanged objects and the actual axiom outputs. This is independent scope and custody review. It gives no new execution credit for those proofs.

## Object recovery

The [historical archive](https://github.com/taco-jpg/p196-algorithm/tree/6b0e7e5b4f0f4bed32e8ac61626583a00f0920f5/reports/research/Serotine91EarlierFiveCuts/51701045075_1/actual-files) and [FastInverse carrier](https://github.com/taco-jpg/p196-algorithm/tree/d629649ae5c49a2f0ed2eaebaa4773f22ade3cbf/research/checkpoints/actual196-continuity/external) supply historical dependencies. The raw Git blob lookup for FastInverse originally returned HTTP 404. Match both the Git blob and the SHA-256 digest after unpacking. The exact 4.19.0 Foundation object is `63f80c5d3211e3835241337b7622593246519fb3`.

## Incomplete sixth-column proof

The proposed `P196.Direct196Nongrowth.HighTailSixth.raw_high_tail_sixth` tests the two consecutive growing maps P→O→N and the nongrowing map N→M on the same words. It assumes the correlated fifth coefficients and the fourth low carry of N equals zero. The proposed bound is M[5] ≤ 13 for tail 17 and M[5] ≥ 16 for tail 18.

The first two compilation attempts failed. Their exact sources and outputs are preserved in `receipts/HighTailSixth/`. The third source normalizes carry indices and supplies the missing upper bound for O[5]. It is pending certification at this checkpoint. No new proved theorem or all-time conclusion is claimed here. P196 remains open.
