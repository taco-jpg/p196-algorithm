# TsatOmittedTarget: enforce omitted target columns
**LEAN-VERIFIED:** the explicit old 2538-clause control has a satisfying assignment, but its exact ordinary decimal step differs from the requested full target.
**LEAN-VERIFIED:** an eight-step complete long-centre target is exact; all nineteen equality channels have the expected finite truth table.
**COMPUTED:** the 15-line guard rejects the wrong target and preserves the valid long-centre, planted, partial, symbolic and unspecified controls; every added q8/q160 T160/C50 constant check already agrees.
This fixes the exact-return predicate used by the constructive mechanism. It supplies no return witness, general encoder soundness theorem, exclusion, or conclusion about 196 or decimal Lychrel existence; earlier compatible T160 runs are unchanged.
Lean: `lean/P196/TsatOmittedTarget/{Controls,CNFControl}.lean`; registry: `lean/registry.d/TsatOmittedTarget.json`.
Code and fixtures: `calculation/decimal_frontier/period-eight-centres/fixed-centre-period-sat-census/omitted_target_guard/`; patch: adjacent `tsat.py`.
Reproduce: `python3 calculation/decimal_frontier/period-eight-centres/fixed-centre-period-sat-census/omitted_target_guard/regression.py`.
Details and provenance: `reports/certificates/target-safety/omitted-full-target-columns.md`.
