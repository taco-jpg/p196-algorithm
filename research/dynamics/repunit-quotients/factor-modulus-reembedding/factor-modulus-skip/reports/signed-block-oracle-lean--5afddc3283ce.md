# Original Lean verification of the signed-block oracle

This module formalizes the general signed-coefficient arithmetic in [cyclotomic-signed-block-rank-bridge.md](cyclotomic-signed-block-rank-bridge.md), using the original numeric decimal reversal and the existing certified `CompressedRankBridge` block packing. The coefficient representation uses natural-number **positive and negative amplitude tapes** x,y instead of signed Int notation: each position has at least one zero, and its signed amplitude is x_i−y_i. Every nonzero amplitude is a palindrome at a common true width a=k+1, has nonzero units, remains width a after subtracting one, and fits below base P=10^(a+z).

For the actual borrow bit u incoming to a block, v outgoing, the normalized block is d=x+Pv−(y+u). With Z=10^z and T=10^k, the exact local padded reversal is written as a natural-number balanced identity:

    paddedReverse (a+z) d + Z*y + Z*T*u + v
      = Z*x + (P+Z*T)*v.

The proof handles all positive, negative, and zero coefficients using the original complement and predecessor reversal lemmas. The real top block is width a, its amplitude strictly positive, and its decrement retains that width. The generic pack is proved Bounded and Full before ordinary reverse10 is used. The actual integer N is the difference of the two base-P evaluations. The recursive balanced identities prove

    reverse10 N + reversed_negative
      = reversed_positive + 11*T*(P−1)*reflected_borrow_word.

For anti-reciprocal signed tapes the reversed positive and negative evaluations swap, hence the literal original step is

    step N = 11*T*(P−1)*reflected_borrow_word.

This is an exact arithmetic oracle over all valid finite coefficient tapes. It is not an assertion that every such source is nonpalindromic, or that the oracle regenerates indefinitely.

`SignedBlockOracle.lean` exact immutable SHA `8d609aba514a6cdd9f8da75ae2ff25cd2fbf8d99` independently passed hash-matched strict Lean 4.19 (warnings-as-errors) and official kernel replay, exit 0. All four printed endpoints (`local_rev`, `pack_rev`, `numeric_oracle`, `anti_oracle`) use standard axioms only. The dependency is the previously verified `CompressedRankBridge` source under `research/checkpoints/compressed-rank-relay/`.
