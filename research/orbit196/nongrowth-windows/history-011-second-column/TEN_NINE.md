> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/TEN_NINE.md).

# The third column at [10,9]

This continues [the unrestricted second-column result](https://github.com/taco-jpg/p196-algorithm/blob/6688b88b5c800506f714e21cfb72da19cd53017c/research/checkpoints/earlier011-second-column/README.md). Both parent modules are imported unchanged. The new namespace is `P196.Direct196Nongrowth.Earlier011TenNine`.

## Strengthening

Assume an admissible full input U, width L at least 3, outer sum 9, first growth bit 0, third growth bit 1 and final second sum G[1] = 9. In the earlier four-row notation this gives G[0] = 10 and **only (U[1],V[1],R[1]) = (0,0,9)**. In particular the raw (4,9,9) option is impossible. The remaining third-column cases are

| U[2] | V[2] | R[2] | G[2] | U at L−3 | V at L−3 | V at L−2 | R at L−2 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 9 | 9 | 9 | 1 | 0 | 0 | 1 |
| 4 | 9 | 10 | 0 | 1 | 1 | 1 | 0 or 1 |
| 9 | 18 | 9 | 9 | 0 | 0 or 1 | 1 | 1 |

The last four columns denote reflected carry bits. These necessary profiles do not assert realizability for any particular suffix or width.

In the excluded arm the reflected U carry at L−2 is one and its ordinary carry at 2 is zero. Consequently the nongrowing emission gives V[2] ≤ 17. The reflected V carry at L−2 forces V[2] ≥ 9. With V[1] = 9 the shifted overflow equation then gives R[2] = V[2]−9 ≤ 8. But the necessary reflected R carry at L−1 forces R[2] ≥ 9. In the remaining arm V[1]=0, reducing the same equation to R[2] = V[2] mod 10 plus the reflected V bit at L−2. The threshold R[2] ≥ 9 leaves V[2] = 9 or 18. The ordinary and reflected equations give the table.

## Evidence

`physical011_ten_nine` proves all rows and the intervening bits. `third_range` projects the disjunction for G[2] and the consequences of either choice. `actual196011_ten_nine` transfers the result to the supplied p and g of the actual orbit at T−6 and T−3 with T≥6. It preserves W=L+2, the first two exact iterates and the entire third active map. No first-hit or termination assertion is made.

The unmodified runner described in README.md applied to Earlier011TenNine compiled the source in 29.624 s, replayed the same object in 12.276 s and checked the imported declarations with all 8, 9 and 13 arguments in 1.900 s, each at exit 0. See logs/Earlier011TenNine.{compile,replay,audit}.01.json. The object SHA-256 is 0288dcf1425491d0a246ca609b3bbcf29703915c46a403e582ceb3d1d2cfd6f5. The three results use only propext, Classical.choice and Quot.sound. ThirdProfiles uses no axioms. The unchanged runner, imports, sources, compressed objects and verification logs remain outside the active build.
