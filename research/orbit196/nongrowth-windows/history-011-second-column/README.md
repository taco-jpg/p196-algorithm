> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/README.md).

# Earlier 011 on a single decimal word

This checkpoint adds a necessary profile and its literal 196 attachment to the sixth outer history in [the earlier-history source](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/e6f7778cfade2cd59558e5dbd9930fb26b0751e7). That source remains outside this proof. No result assumes a selected seed, a first hit, or a condition on the rest of the word beyond admissibility. **Decimal196 is open.**

## Statements

* `P196.Direct196Nongrowth.Earlier011SecondColumn.physical011_second_profiles` takes one admissible word U of width L at least 2, U[0] = 9, no growth at U, and growth at R where V = nextColumns(U,L) and R = nextColumns(V,L). It derives the middle growth, the outer sums 18, 9, 10 and the complete correlated second-column relation below. In particular the middle growth is redundant as a hypothesis.
* In the same namespace `inverse011` inverts the relation. If G[1] is at most 7, R[1] = G[1]+10 and V[1] is G[1]+1 or G[1]+10, with distinct reflected carries. At G[1] = 8 only (U[1],V[1],R[1]) = (9,18,18) remains. At G[1] = 9 the raw possibilities are (0,0,9) and (4,9,9). No value above 9 survives.
* `P196.Direct196Nongrowth.Earlier011Actual196.actual196011_second_profiles` takes supplied canonical digits p and g of the actual 196 orbit at T−6 and T−3, T at least 6, with the same two growth conditions on the iterates of U = columnSum p L. It proves W = L+2, the two exact intermediate iterates, the width and complete active-index map from the third iterate to g, and the same profile for that g. No equality is asserted on inactive tails.

Use a,b,c,z for the second sums of U,V,R,G. The reflected bits s,k,h,j are carries in U at L−2, V at L−2, V at L−1, R at L−1. First U at L−1 and U at 2 both have zero carry. R at L has carry one. Thus a+s ≤ 9 and b = 2a+s. The four cases of `SecondProfiles` are

| b | h | c | z | Further restriction |
| --- | --- | --- | --- | --- |
| 0 | 0 | 9 | 9 | j = 1 |
| 1 through 8 | 0 | b+9 | b−1 | none |
| 9 | 1 | 9 | 9 | k = j = 1 |
| 10 through 18 | 1 | b | b−10 | none |

The table describes necessary conditions. Common inner columns may remove rows. The proof uses the verified reflected carry recurrence together with the distinct nongrowing and growing emission equations. In particular the overflow equation combines adjacent input columns. The special prefix [10,8,10] has a deeper ancestry result already recorded at [8f043050](https://github.com/taco-jpg/p196-algorithm/commit/8f043050f1f954b3d049b0363a12082e3cc6f07e). No replay of that proof is needed.

## Exact verification

Based on main `24312e308a8bac32b6d3105f1531c98e688690c3`. The pinned toolchain is Lean 4.19.0, commit 6caaee842e94. Official lean4checker v4.19.0 is commit e11f65c651edd58d68ba260015d2bfde5102cd7f. The imported Foundation source and approved object are Git blobs 8a865176625283648a8a20dd2411ed77670eb0a2 and 63f80c5d3211e3835241337b7622593246519fb3. PrefixObstruction is bddb63494cb05566e4013ecc37bb0ad00c35c7d6 and 7bbdf87ad28a1040ac59b71a319a946d139d7ad0. SHA-256 checks are in logs/inputs.sha256. Both providers were reused unchanged. The canonical transfer uses the same verified representation and active-range uniqueness APIs as the [earlier 100 attachment](https://github.com/taco-jpg/p196-algorithm/commit/4d14722eada3e65f916f252d98056c36bfed1b6f).

Each succeeding compile, same-object replay and imported full-type audit exited 0. Logs record the exact command, source and object digests, outputs and resource use. `SecondProfiles` uses no axioms. Both physical and actual theorems use only propext, Classical.choice and Quot.sound. The inverse uses only propext and Quot.sound. Compile 01 for the physical module failed to discharge one division case and timed out on the unsplit inverse disjunction. Its log and rejected source are retained separately. Compile 02 isolates the bounded divisions and eliminates each disjunct directly.

The .lean.in sources and audits are inactive. To reproduce in a fresh tree copy the .lean.in files under P196 and audits with .in removed, copy run.py and logs/inputs.sha256, install the four pinned provider files at the paths in logs/inputs.sha256 and put both toolchain binaries on PATH. Run from that tree with a new log tag.

```sh
for mod in Earlier011SecondColumn Earlier011Actual196
do
  python3 run.py "$mod" compile local
  python3 run.py "$mod" replay local
  python3 run.py "$mod" audit local
done
```

For reuse without compiling these modules the exact accepted .olean objects are compressed with gzip alongside the sources. Verify the uncompressed digests against the successful logs. This research checkpoint is separate from the active inventory and makes no assertion of a repository-wide verification.
