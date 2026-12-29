# Recovering the first successor from future carries

This isolated checkpoint depends on [the checked Row and Window objects in PR 518](https://github.com/taco-jpg/p196-algorithm/tree/ab4ae7ce315fe2ef7b4a8052447310b5dd7c2a98/research/checkpoints/ordinary-temporal-carry). It changes no active Lean module or registry. **The decimal 196 question remains open.**

## Exact readout

For a positive canonical width-L source n and N successive ordinary additions, start with T = 0 and W = 1. For each addition let g be its final carry and let R be the decimal number formed by reading the incoming carry bits in increasing column order at the physical output width. Include the initial zero and, precisely for a growing addition, the final one. Update T to (2 + 9g)T + R and W to (2 + 9g)W. Write x(i) for the ordinary orbit from n.

[Forward.lean](P196/TemporalCarry/Forward.lean) exports five theorems in `P196.TemporalCarry`.

* `scaled_remainder` gives 10^k x(N+1) < 10^L W for N ≥ 6k+4. Combine the prior width upper bound with 2³ · 11³ ≥ 10⁴. Replacing a rise by a stay only improves the bound relative to decimal place growth.
* `recover_step` gives **x(1) = 1 + floor(99T/W)** for N ≥ 6L+4. Indeed the prior telescope says x(N+1) + 99T = W x(1), and the remainder lies strictly between 0 and W.
* `recover_eq_iff_pairs` identifies equality of these readouts with equality of the full pair-sum words for two canonical sources of equal width. The two sufficiently long horizons may differ. This uses the existing inverse theorem. The earlier eleven-row injectivity result compares complete aligned carry histories. The new criterion compares two scalar readouts.
* `step_palindrome_iff_test` and `palindrome196_iff_test` give a test at every positive source, including every clock s on the 196 orbit. At the first row write g₀ and R₀ for the growth bit and carry code. For N ≥ 6L+4, the successor is a palindrome exactly when
  * g₀ = 0 and R₀ = 0, or
  * g₀ = 1 and **99T < 11R₀W ≤ 99T + W**.

The second case selects the unique integer in the rounding interval by the row identity. This uses future information and leaves all source clocks to check. It does not determine the original split of each digit pair.

## Verification

The immutable main source is `24312e308a8bac32b6d3105f1531c98e688690c3`, with Foundation blob `8a865176625283648a8a20dd2411ed77670eb0a2`. Imported object hashes are recorded in [gate.py](gate.py) and every command receipt. The isolated original source and compiler output have SHA-256 values `6f70b48a211b323457c99f06727b70951e9a6e7c024549e63ffed96961cf13a4` and `934fa3c03833b27ee6a76c9d13a5e4ac264eb41210ddb4e893e3d0a0b667ad60`. The latter is preserved as [xz](P196/TemporalCarry/Forward.olean.xz). [First attempt](logs/Forward-01) preserves the failed rounding rewrite and its exact source. [Corrected run](logs/Forward-02) passed all three checks with exit 0. [Imported audit](ForwardAudit.lean) rechecks the five signatures. Only `propext` and `Quot.sound` occur for the scaled estimate, with `Classical.choice` additionally present in the remaining four [axiom lists](logs/Forward-02/audit.log).

With Lean 4.19.0 (6caaee842e94), the pinned objects accessible below P196, the matching checker on PATH and LEAN_PATH set to the checkpoint directory, the commands were

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/TemporalCarry/Forward.olean P196/TemporalCarry/Forward.lean
lean4checker P196.TemporalCarry.Forward
lean -D Elab.async=false -D warningAsError=true -j1 ForwardAudit.lean
```

The harness takes LEAN_BIN, CHECKER and OBJECT_ROOT as environment variables. Run it in a fresh isolated directory with a fresh receipt suffix. No prior theorem was recompiled. These are module-level checks only.

## Limited observations, first draft

The [first Prefix source](logs/Prefix-01/Prefix.lean.txt) and [audit](logs/Prefix-01/PrefixAudit.lean.txt) are preserved as text pending the first compiler result on the shared host. They are **unverified**. The intended theorem bounds the normalized successor from at most p low carries and the final carry at each of 6p+4 steps. Only the earlier Forward endpoints are checked in this checkpoint.
