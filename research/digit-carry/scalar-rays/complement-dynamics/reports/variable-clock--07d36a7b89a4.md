# Exact variable-clock complement state

`VariableClockComplement.lean` extends the adjacent `GeneralGFReducedRay` to every original clock. A valid state consists of decimal endpoints a,b and padded digit row d of positive inner width. The represented numeral has inner digits 9−d. The original next step is exactly the autonomous `next`:
- c=a+b≥10: genuine growth;
- c=9 and the normalized sum+1 has zero terminal carry: genuine growth;
- otherwise: genuine flat step, with exact normalized successor endpoints.

`flat_step`, `growth9_step`, `next_valid`, `next_numeric`, `orbit_match`, `variable_clock_existence` independently recompiled under Lean 4.19 warnings-as-errors and replayed with official lean4checker, standard axioms only. Exact source d881c4abfd3ffc274702d77632780b0b9d35ebfe; dependency adjacent GeneralGFReducedRay 16080204f76c022bdbcb94081db0432a74fa2e68 and its manifest.

This is a complete arithmetic reformulation, not a safe invariant or an actual seed. The criterion `variable_clock_existence` still requires every represented actual iterate to be nonpalindromic. No calendar choice, cap-width hypothesis or changed reverse-add operation is introduced.

Replay with the adjacent exact source closure: first compile GeneralGFReducedRay.lean with `LEAN_PATH=. lean -DwarningAsError=true -o GeneralGFReducedRay.olean GeneralGFReducedRay.lean`; then compile this file likewise and replay with official lean4checker.
