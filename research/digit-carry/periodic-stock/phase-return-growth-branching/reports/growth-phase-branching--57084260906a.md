# Phase-return growth branching

This checkpoint records an exact all-length family of genuine post-growth folded words whose trajectories merge after a flat step. A 24-clock phase return then gives exponentially many distinct predecessors of a single growth-return target. This is an obstruction to strictly positive phase-conditioned product weights for a proposed inverse measure; it does **not** prove absence of general weighted or DFA certificates, prove 196 is Lychrel, or construct a decimal Lychrel seed.

## Exact physical identities

At the left opposite-nine stock of the P53 two-stock timer, the original G transducer has a complete port loop:
* source tile `[9,9,9,9]` emits `[9,9,9,9]`;
* source tile `[4,9,14,9]` emits `[14,14,4,4]`.

Both use the same port before and after each tile. At the next true flat clock, both emitted tiles map to `[9,9,9,9]` at the same complete port. The choices are independent. The true head and center are explicitly certified by `CompleteStep` using the existing original transducer.

Lean endpoints in `Fusion196.P53GrowthBranchCycle`:

* `variant_birth`: every variant is a genuine G output.
* `collapse`: all variants of the same length have exactly the same next word.
* `variant_inj`: distinct Boolean tile-choice lists give distinct variants.
* `phase_return_repeat`: after any positive number of 24-clock periods the exact target has six additional nine cells per period and three fewer eighteen cells per period, with the same phase.
* `phase_mass_same`, `phase_width_delta`, `phase_growth_count`: pair sum returns exactly, halfwidth increases by three per period, and six growth clocks occur per period.

The right eighteen stock is selected large enough for the specified finite number of periods. No indefinitely surviving timer is asserted.

## Weight obstruction

Fix the number of periods and let the number of independent tiles be \(k\). The source words include \(2^k\) distinct genuine growth roots, with stock blocks either \(9^4\) or \((14,14,4,4)\), all mapping at the same number of growth epochs to one target. In a strictly positive letter-product weighting at the common phase, the sum of source weights has a factor
\[
(p_9^4+p_{14}^2p_4^2)^k,
\]
whereas the target has a factor \(p_9^{4k}\) and only constant-size extra factors for the fixed period count. Hence no such product weighting can satisfy the inverse subinvariance inequality for the growth-return map on a domain containing all these variants. This argument also applies to phase tags that are shared by these words and the returning target (e.g. parity, exact pair mass, or suitable fixed width residues). The exhibited phase-return family belongs to residue zero modulo 9; there is no claim about arbitrary tags or a unit-only support.

## Verification

* Exact source Git blob: `3af7d14625d47a0662ba141db7015877c4490224`.
* Lean 4.19.0, `warningAsError=true`: PASS.
* Official `lean4checker` module replay of the identical source: exit 0.
* Endpoint axiom audit: `propext`, `Quot.sound` only (the finite clock-count endpoint has no axioms). No `sorry`, `admit`, or `native_decide`.

The source imports the existing verified `MultiwallCutMacro` and `NeutralSwitchNumeric` providers. Replay it after staging their original dependency closure; the source does not redefine the physical relation.
