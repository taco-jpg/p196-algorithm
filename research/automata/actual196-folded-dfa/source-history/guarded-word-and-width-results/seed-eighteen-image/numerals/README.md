> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/seed18-image/numerals/README.md).

# Two independent decimal runs and the divisibility obstruction

**Decimal P196 remains open.** This completes the two numeral drafts at 9238ba72af8edf96115d7f69fc5ec275f4b6678b using the verified grid at b87abfefb06a12bb51e30252ce2343573190a677.

* Seed18Numeral defines an ordinary decimal numeral with r nines, a 1, then 2s+1 nines, a 6 and r more nines, written most significant digit first. The zero pair is 196. The map is injective, canonical, positive and nonpalindromic. Its fold has r copies of pair 18 followed by pair 7 and s copies of pair 18 with centre 18. No positive integer has this numeral as its next reverse-add iterate. Under a closed safe DFA accepting this fold, numeral_of_accepted proves IsLychrel, including time zero.
* Seed18Cover proves ordinary_grid and divisibility_box. Any closed safe DFA containing the literal 196 seed with injective action of 18 would force all the numerals at pairs of multiples of one common positive divisor to be decimal Lychrel numbers. This divisor can exceed any prescribed threshold. The theorem bare_noninjective_of_cover at the original Boolean checker gives a sufficient obstruction. For each prescribed positive divisor, exhibit one nonzero pair of multiples whose numeral reaches a palindrome at some time. The time may depend on both counts. **This Cover hypothesis is unproved.** No passing certificate is supplied.

All twelve public theorem checks passed. Two numeral attempts needed a sharper reflected digit contradiction. A missing import and namespace were corrected for the Cover consumer.

## Verification

Copy the two .lean.in sources and their audit scripts here to .lean names in a scratch directory. Use Lean 4.19.0 at 6caaee842e94 and lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f. Use the exact prior Seed18 modules in this checkpoint and the main imports pinned by imports.json. Set LEAN_PATH to include the scratch directory and the dependency roots. For each module M in the order above, run

```sh
lean -j1 -o "$M.olean" "$M.lean"
lean4checker -v "$M"
lean -j1 "${M}Audit.lean"
```

The corresponding receipts preserve the commands, exact source and object digests, outputs, timings and earlier failed variants. Each replay and subsequent imported axiom check used the unchanged compiled object. Only propext, Classical.choice and Quot.sound occur. Decode each supplied object with Base64 followed by XZ decompression to recover its bytes. The files stay outside the active build. Canonical integration and full repository verification remain separate.
