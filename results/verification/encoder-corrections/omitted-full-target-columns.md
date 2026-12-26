# TsatOmittedTarget: enforce omitted target columns
**LEAN-VERIFIED:** the explicit old 2538-clause control has a satisfying assignment, but its exact ordinary decimal step differs from the requested full target.
**LEAN-VERIFIED:** an eight-step complete long-centre target is exact; all nineteen equality channels have the expected finite truth table.
**COMPUTED:** the 15-line guard rejects the wrong target and preserves the valid long-centre, planted, partial, symbolic and unspecified controls; every added q8/q160 T160/C50 constant check already agrees.
This fixes the exact-return predicate used by the constructive mechanism. It supplies no return witness, general encoder soundness theorem, exclusion, or conclusion about 196 or decimal Lychrel existence; earlier compatible T160 runs are unchanged.
Lean: `lean/P196/Obstructions/EncodingCounterexamples/OmittedTargetGuard/{Controls,CNFControl}.lean`; registry: `lean/registry.d/obstructions/encoding-counterexamples/omitted-target-guard/TsatOmittedTarget.json`.
Code and fixtures: `calculation/boundaries/periodic-lattice-centres/sat-windows/omitted_target_guard/`; patch: adjacent `tsat.py`.
Reproduce: `python3 calculation/boundaries/periodic-lattice-centres/sat-windows/omitted_target_guard/regression.py`.
Details and provenance: `reports/verification/encoder-corrections/omitted-full-target-columns.md`.
