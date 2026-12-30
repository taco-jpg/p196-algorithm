> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/decimal-u904-ancestry/README.md).

# Four-column ancestry of the 011 history

**Source checkpoint. Verification is pending.** This inactive proof uses Lean 4.19.0 on base `24312e308a8bac32b6d3105f1531c98e688690c3`. Its theorem names describe targets until compilation, same-object kernel replay and imported type/axiom audits pass. P196 is open.

The 011 third-column profile at [4996916d](https://github.com/taco-jpg/p196-algorithm/commit/4996916d0b01a52508019fc17ffad92267296835) leaves U[2]=4 with carry U (L−3)=1 or U[2]=9 with carry U (L−3)=0 for a supplied G[1]=9. The first alternative forces U[3]≥9. The proposed cut takes **all** ten terminal words [9,0,4,k] with k=9 through 18, in increasing column index. It uses no additional observed carry, no assumed clock prior to U and no first-hit assumption.

The candidate table uses 11 layers of sizes 10, 6, 4, 4, 5, 4, 5, 13, 8, 2, 2 followed by the empty set. For every row w the certificate asks that its reversal differ from w and that every `SevenColumn.fastPrefixPredecessors w` belong to the next layer. The nonsymmetry check is essential. It prevents an actual four-column target from being the entire width-four folded word of a shorter parent. Every projected parent thus supplies all four columns. Membership at any age t in layer j should force j+t<11 and seed width at least 4. The actual seed width is 3.

The source files end in `.lean.in` to exclude them from the main build. The proposed numeric endpoint is `P196.Direct196Nongrowth.FourColumnAncestry.numeric904_bound`, with `actual196904_zero` and `P196.Direct196Nongrowth.Earlier011Ancestry.actual196011_third_nine` applying it to all ages and the same supplied rows at T−6 and T−3. No claim is made for the existence or exclusion of the 909 arm.

## Exact imports

* Foundation and PrefixObstruction sources on the pinned main and unchanged objects a36f2faf and d9d0de75.
* [ActualPrefix and PrefixInverse](https://github.com/taco-jpg/p196-algorithm/tree/6b0e7e5b4f0f4bed32e8ac61626583a00f0920f5/reports/research/Serotine91EarlierFiveCuts/51701045075_1/actual-files/P196/Agent104P620Witness) archived object Git blobs 7cd926df87bdca9f2e8066fec3d81d6abe41bb80 and 041e8cd73f6159c35361b55dcd1cb7591a36702f.
* [FastInverse carrier](https://github.com/taco-jpg/p196-algorithm/tree/d629649ae5c49a2f0ed2eaebaa4773f22ade3cbf/research/checkpoints/actual196-continuity/external) base64 and gzip, raw SHA256 f522f5c7b5b2cab22727ebf65aa41b40f38b4fef402fa9122e4471ebf5cde6f8.
* [Earlier011SecondColumn, Earlier011Actual196 and Earlier011TenNine](https://github.com/taco-jpg/p196-algorithm/tree/4996916d0b01a52508019fc17ffad92267296835/research/checkpoints/earlier011-second-column) unchanged objects ec915ff1, 28592427 and 0288dcf1.

The first strict command is `lean -j1 -DautoImplicit=false -DwarningAsError=true -DElab.async=false -o P196/Direct196Nongrowth/FourColumnAncestry.olean P196/Direct196Nongrowth/FourColumnAncestry.lean` with a unified isolated LEAN_PATH. Each new object must also pass `lean4checker -v` and a separate imported audit. Shared providers are read only. Full repository catalog and build gates are outside this sparse source checkpoint.
