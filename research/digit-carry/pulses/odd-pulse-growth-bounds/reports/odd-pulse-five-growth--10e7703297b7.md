# Five-growth bound for an isolated odd pulse

This checkpoint gives a finite, exact obstruction to one proposed construction of a decimal Lychrel orbit. It does **not** assert that any decimal seed is Lychrel.

Work in the original folded carry transducer. An odd ordinary raw column is `q = 9 + 2u`, where `u ∈ {-4,…,4}`. If adjacent carries have the stipulated opposite orientations, the original emissions give the signed flat map `2u − 5 sign(u)` and the signed growth contribution `u − 5 sign(u)`. For an isolated leading nonzero pulse (preceding ordinary raw column 9 at every growth), the first two deviations obey the exact `Step` relation in this module.

The five-growth bound follows from a finite rank on their two residues modulo 5. The relative next-to-first residue increases by one per growth; when the second coefficient is zero, the next growth produces an equal nonzero pair. Flat steps preserve equality, which excludes a further opposite-cut growth. The rank is at most five; flat steps do not increase it and growth steps decrease it strictly.

`actual_flat_cell`, `actual_growth_cell`, `actual_flat_step`, and `actual_growth_step` explicitly use the original `Transition` and `emit` definitions. `at_most_five` applies the rank to arbitrary chronological paths satisfying those hypotheses. There is no assertion that every true orbit enters or remains in this isolated-pulse class. Genuine boundary injection, non-odd columns, or non-isolated reservoirs are not excluded.

Verification: Lean 4.19.0 strict replay independently repeated; official Lean 4.19.0 kernel checker PASS for all six printed endpoints, as confirmed by the coordinating researcher. Axioms are limited to `propext` and `Quot.sound` (the finite `opposite_formula` is axiom-free). No `sorry`, `admit`, or `native_decide`.

Source blob: `6a7b37ca6027d11b1a37f599e9e034775ef81e9b`. Original folded transducer definitions provider: `7742b0b922e0e2de96fa9fba46253f11d211bac2`. Native strict replay receipt: `96e72537d0beba69b2cf2dac0846cb3cb81c575d`.
