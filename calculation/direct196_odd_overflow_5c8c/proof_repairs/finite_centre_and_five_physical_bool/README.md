# Two Boolean-conjunction proof repairs

Status: source-only compatibility repair; native verification is pending. P196 is undecided.

Each module changes exactly one tactic line, from `apply Bool.and_eq_true.mpr` to `simp only [Bool.and_eq_true]`. The following `constructor` and both subproofs remain unchanged. This uses the Boolean equality as a simplification rule instead of treating it as an implication pair. The earlier H native log exposed the analogous `.mp` failure. The two `.mpr` occurrences here are source-inferred compatibility risks, not observed native failures for these modules.

`FiniteCentreClosure.takeColumns_all` is private. Its nine public theorem types and existing full9 audit are unchanged. `BFivePhysicalGap.physical_even_centre_test` keeps its complete type and proof after the opening conjunction step; the full6 audit explicitly instantiates all six public theorem types and prints their axioms.

The `reference` directory contains complete original suppliers. `delta.json` pins original provenance, original/repaired body identities and every public/private theorem header. `source_checks.json` records the exact inverse and unchanged interfaces. No mathematical result is promoted by these source checks. No active source, native workflow, admission control or resource setting is changed.

Native consumers of the actual-seventeen finite-centre and return-parity packets should use the repaired FiniteCentreClosure body. Consumers of the physical-gap, odd-return and odd-gap-eleven packets should use the repaired BFivePhysicalGap body. These supplier changes do not enter the current H zero-tail target. All dependent claims remain pending their own native verification and transitive audits.
