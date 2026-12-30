> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/ordinary-carry-rounding/README.md).

# Recovering the first successor from future carries

The archived sources and audits use `.lean.txt` to stay outside the active Lean registry and catalog. Restore the four `.lean` suffixes in a private verification directory before running the historical harness. The original source bytes, objects, receipts and README are preserved at the original PR head `bee509ccbc21f21ab8520c3f581f932c49c08eca`; the failed and pending variants remain inert.

This isolated checkpoint depends on [the checked Row and Window objects in PR 518](https://github.com/taco-jpg/p196-algorithm/tree/ab4ae7ce315fe2ef7b4a8052447310b5dd7c2a98/research/checkpoints/ordinary-temporal-carry). It changes no active Lean module or registry. **The decimal 196 question remains open.**

## Exact readout

For a positive canonical width-L source n and N successive ordinary additions, start with T = 0 and W = 1. For each addition let g be its final carry and let R be the decimal number formed by reading the incoming carry bits in increasing column order at the physical output width. Include the initial zero and, precisely for a growing addition, the final one. Update T to (2 + 9g)T + R and W to (2 + 9g)W. Write x(i) for the ordinary orbit from n.

[Forward.lean](P196/TemporalCarry/Forward.lean.txt) exports five theorems in `P196.TemporalCarry`.

* `scaled_remainder` gives 10^k x(N+1) < 10^L W for N ≥ 6k+4. Combine the prior width upper bound with 2³ · 11³ ≥ 10⁴. Replacing a rise by a stay only improves the bound relative to decimal place growth.
* `recover_step` gives **x(1) = 1 + floor(99T/W)** for N ≥ 6L+4. Indeed the prior telescope says x(N+1) + 99T = W x(1), and the remainder lies strictly between 0 and W.
* `recover_eq_iff_pairs` identifies equality of these readouts with equality of the full pair-sum words for two canonical sources of equal width. The two sufficiently long horizons may differ. This uses the existing inverse theorem. The earlier eleven-row injectivity result compares complete aligned carry histories. The new criterion compares two scalar readouts.
* `step_palindrome_iff_test` and `palindrome196_iff_test` give a test at every positive source, including every clock s on the 196 orbit. At the first row write g₀ and R₀ for the growth bit and carry code. For N ≥ 6L+4, the successor is a palindrome exactly when
  * g₀ = 0 and R₀ = 0, or
  * g₀ = 1 and **99T < 11R₀W ≤ 99T + W**.

The second case selects the unique integer in the rounding interval by the row identity. This uses future information and leaves all source clocks to check. It does not determine the original split of each digit pair.

## Verification

The immutable main source is `24312e308a8bac32b6d3105f1531c98e688690c3`, with Foundation blob `8a865176625283648a8a20dd2411ed77670eb0a2`. Imported object hashes are recorded in [gate.py](gate.py) and every command receipt. The isolated original source and compiler output have SHA-256 values `6f70b48a211b323457c99f06727b70951e9a6e7c024549e63ffed96961cf13a4` and `934fa3c03833b27ee6a76c9d13a5e4ac264eb41210ddb4e893e3d0a0b667ad60`. The latter is preserved as [xz](P196/TemporalCarry/Forward.olean.xz). [First attempt](logs/Forward-01) preserves the failed rounding rewrite and its exact source. [Corrected run](logs/Forward-02) passed all three checks with exit 0. [Imported audit](ForwardAudit.lean.txt) rechecks the five signatures. Only `propext` and `Quot.sound` occur for the scaled estimate, with `Classical.choice` additionally present in the remaining four [axiom lists](logs/Forward-02/audit.log).

With Lean 4.19.0 (6caaee842e94), the pinned objects accessible below P196, the matching checker on PATH and LEAN_PATH set to the checkpoint directory, the commands were

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/TemporalCarry/Forward.olean P196/TemporalCarry/Forward.lean
lean4checker P196.TemporalCarry.Forward
lean -D Elab.async=false -D warningAsError=true -j1 ForwardAudit.lean
```

The harness takes LEAN_BIN, CHECKER and OBJECT_ROOT as environment variables. Run it in a fresh isolated directory with a fresh receipt suffix. No prior theorem was recompiled. These are module-level checks only.

## Precision independent of width

[Prefix.lean](P196/TemporalCarry/Prefix.lean.txt) reads a limited part of each ordinary carry row. At current **input** width l a p-place probe P reads c₁,…,c_p for growth, or c₀,…,c_(p−1) for no growth. Pad on the right with zeros past the row. In arithmetic terms P = floor(10^p R / 10^l). The binary remainder satisfies 0 ≤ 9(10^p R − 10^l P) < 10^l.

Initialize A = v = 0 and W = 1. On each probe use f = 2 + 9g, then update A ← fA + 10^v P, W ← fW and v ← v+g, using the **previous** v in the first update. The identity f = 1 + 10^g absorbs the omitted tail at each step. The six new endpoints establish the following.

* `probe_congr` and `probe_bound` identify the required physical bits and the remainder estimate. `partial_congr` permits different input widths with matching observations.
* `partial_bound` proves 0 ≤ 9(10^p T − 10^L A) ≤ 10^L W − 10^(L+v) at every length.
* `step_band` places 10^p x(1) / 10^L strictly between 99A/W and 99A/W + 12 whenever N ≥ 6p+4.
* `growing_prefix_guard` gives two **necessary** integer tests for a palindrome after a growing first addition. They involve only P₀, A and W. Both 11P₀W < 99A+12W and 81A < (9P₀+1)W must hold.

[First run](logs/Prefix-01) preserves the failed source, including the missing namespace qualifier, invalid rewrite arguments and arithmetic proof attempt. The [corrected run](logs/Prefix-02) passed the same compile, replay and imported [signature and axiom audit](PrefixAudit.lean.txt), substituting Prefix for Forward in the commands above. Only `propext` and `Quot.sound` occur for the two congruence proofs. The other four lists also use `Classical.choice`. Exact SHA-256 values for the source and [original object](P196/TemporalCarry/Prefix.olean.xz) are `062a53cdd4a0ef2c1f25fe0cf80df53dbcf54c1f8506f2f6a31623e726bed688` and `bc9cd39e728de9991e50b0bfb44540ba54bb3ec1f920380fbd3233c567e3bf6c`. This module imports [Forward at 04f55626](https://github.com/taco-jpg/p196-algorithm/tree/04f5562682524bf708fb705d6e28355d45a4b9d8/research/checkpoints/ordinary-carry-rounding).

## Half-width converse, source only

[Half input and audit](logs/Half-01) are unverified pending a first single-threaded run via the shared queue. The draft attempts an absolute reversal-gap estimate and a converse at p = ceil(L/2)+2 at canonical width L. Eleven previous Forward and Prefix endpoints have completed their three checks. The draft adds no verified claims.
