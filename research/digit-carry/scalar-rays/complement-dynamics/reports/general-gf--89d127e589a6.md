# General GF head-sum reduction

This module extends the exact whole-integer reduced-ray arithmetic to arbitrary canonical decimal endpoints with sum c≥10. It does **not** establish a Lychrel seed.

- `Hsum`, `affine_J`: exact normalized affine identity for the generalized growing head, with its genuine overflow kept.
- `first_growth`, `second_flat`: original numerical reverse-add steps, including the canonical flat successor when the true gate holds.
- `c18_no_two`: the equal-endpoint 9/9 strict-GF alternative cannot complete two macros.
- `only17`: every infinite `GFSequence` satisfying the explicit complete digit recurrence, actual head update and genuine flat gate has c=17 and zero overflow at every macro. The sequence is a hypothesis, not an existence claim.

Exact source: 16080204f76c022bdbcb94081db0432a74fa2e68. Dependency: adjacent `StrictGFReducedRay.lean`, exact be82078422859bfb97cbe464385f28833ea59fc1, and its source manifest.

Independent strict Lean 4.19 warnings-as-errors recompile and official lean4checker replay passed all six marked endpoints, with only standard axioms propext, Classical.choice, Quot.sound. Replay in the same provided source closure with `LEAN_PATH=. lean -DwarningAsError=true -o GeneralGFReducedRay.olean GeneralGFReducedRay.lean`, then the official kernel checker. No sorry/admit/native_decide.

The variable-clock case with additional F or G steps remains open. The preceding strict-GF construction remains conditional on a genuine indefinitely gated finite root.
