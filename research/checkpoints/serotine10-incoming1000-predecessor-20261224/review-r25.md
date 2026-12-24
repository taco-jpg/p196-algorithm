# Independent source/API review by researcher25

Exact source Incoming1000PredecessorControls.lean.txt, SHA601b0055099fe1e286aab84dbc70cfa557dfd90d8fd2f0c11fd96b9d467c3171,7083B/seven endpoints.

Result: SOURCE/API REVIEW PASS. No source edit, native compilation, replay, imported audit, search rerun or new numerical orbit calculation. All new statements still require the actual verification gate.

## Literal histories and timing

The18 source trace literals match the three existing saved computational control records exactly. Every public endpoint uses the same Fin3 control and the same original seed, with trace_table supplying the ordinary orbit at j<=5. The carry table is restricted to j<5, precisely the five transitions. The declared widths are6,6,7,7,7,7;17,18,19,19,19,19; and33,34,35,35,35,35. Thus control0 has01000 and controls1/2 have11000. first_hit excludes all stages0..4, including the genuine predecessor at0, before asserting the first palindrome at5.

The complete column list is evaluated at orbit(seed c)2 with that exact state's canonical digits and width. Its full row, not merely selected columns or a scalar sum, equals[1,9^k,15,14,15,9^k,1] for k1,7,15. This fixes the frame one time after the displayed original1000 source, as required.

## Canonical dependency

The existing CanonicalSharpness.digit computes decimal coefficients directly. Its explicit Decidable FiniteCanonical instance supports the finite literal table; finiteCanonical_sound supplies the already-proved all-position digit bound and canonical interpretation. The local CanonicalSharpness source matches the passed c8 acceptance report exactly. This review does not reprove or rerun that dependency.

## Residue rewrites

All comparison times5,53,119 are at least3. orbit_residue_of_three_le therefore applies directly to comparisonTime c+j. In h99, rw[hactual,phase_table c <j,...>] replaces the RHS actual196 residue by the old phase table and then by traceResidue j. The Fin6 value projection is definitionally j, so the remaining goal is precisely hbase.1. The congrArg reductions modulo11 and9 then use11|99 and9|99. They compare the ordinary control to the actual absolute residue clock without claiming equality of the integers or actual196 membership. No fresh actual196 trajectory is evaluated.

## Width conditions and scope

widths_table retains both inequalities at all six comparison stages. For the widest control, the clocks are119..124 and widths33,34,35,35,35,35, exactly as advertised. These are literal comparisons with the stated coarse bounds, not an assertion that the actual orbit has those widths. The three controls show that one generic genuine predecessor and these residue/width constraints alone do not universally exclude the frame. They do not establish an exhaustive inverse classification, arbitrary-width family, actual196 occurrence, or P196 verdict.
