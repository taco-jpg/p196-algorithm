> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/earlier011-second-column/GROWING_TEN.md).

# A common exclusion for the final growth in 001, 011 and 101

For three consecutive decimal coefficient rows R → G → E, suppose R grows and G[0] = 10. Then **G[1] = 9 forces E[1] = 0**. The apparent E[1] = 1 option at that head can occur only after a nongrowing incoming edge. This applies to any starting number and every width.

## Proof

The outer shifted balance forces R[0] = 9. Its forward carry at index 1 is zero and reflected carry is one, so R[1] ≥ 9 and G[1] = R[1] mod 10. A reflected one at index 1 of G would force G[1] = R[1] = 9. This contradicts the accepted finite matched-nine theorem at that very index. Therefore G has reflected carry zero at index 1. Since G[0] = 10, the next step grows and E[0] = 1, E[1] = (G[1]+1) mod 10.

If G[1] = 9, its next reflected carry is zero too. Hence G[2] ≤ 9. The next shifted balance forces E[2] = 9 when G[2] = 9 and E[2] = G[2]+10 otherwise. This excludes the E[1] = 1 alternative of the [25-head source](https://github.com/taco-jpg/p196-algorithm/blob/479d241a68b371f2a4d0e18d8bfb02630d8ae31f/research/checkpoints/f86-k3-full-refinement-20261225/draft/K3NotNineHeadRefinement.lean.txt) in each final-growing history. The original first-hit source is neither imported nor assigned new verification status. No exclusion is claimed for the whole [10,9] head.

## Evidence

In `P196.Direct196Nongrowth.GrowingTenForward`, theorems `growing_ten_reflected_zero` and `growing_ten_forward` give the physical results. `canonical_growing_ten` keeps arbitrary supplied canonical R,G,E at times t,t+1,t+2 on the same orbit. Both widths and both complete active maps are derived. `actual196_one_forces_nongrowth` gives the contrapositive for the actual orbit at T−4, T−3, T−2 for every T≥4.

Alongside README.md's two providers, reuse [the admitted ray source and binary pair](https://github.com/taco-jpg/p196-algorithm/tree/d9b7c02a4de118638461bc4f4541981a7dba3071/research/checkpoints/earlier011-second-column/reused/P196/Direct196Nongrowth) as P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.{lean,olean} under the local Lean root. The receipt references the original Git objects 1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903 and c8b6795efb31e5be4b10d73fafafc27c185ab55f. Both SHA-256 digests agree with [admission 013d2e9b](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/013d2e9b0ca67af8319e961f829375a7b59cd75c) and logs/ray-inputs.sha256. The source's historical uncompiled header predates the admission. No donor was built or replayed.

Use the same run.py method with GrowingTenForward. Successful logs are GrowingTenForward.compile.02.json (30.020 s), .replay.01.json (19.336 s) and .audit.02.json (2.111 s), all exit 0. The same object SHA-256 749f0cc2f4eb0b8fd2e011ea4cff624021f937f0f28186e83a446346356d2eb8 passed all stages. The 8/8/13/14-argument imported audit prints only propext and Quot.sound for the first result, plus Classical.choice for the other three. Compile 01 had two redundant tactics after solved goals. Audit 01 misspelled the axiom command. Both failures and their exact input files remain in the packet. Only the corrected audit was run after the successful replay.
