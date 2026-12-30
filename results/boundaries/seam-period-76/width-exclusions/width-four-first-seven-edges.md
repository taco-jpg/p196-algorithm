# N76WidthFourExclusion — original width-four seam exclusion
Label: LEAN-VERIFIED.
Scope: decimal rec0/U20/V3 N76, displacement 10, original phase 0 and moving trims.
No seam family with `(Q 0).length=4` satisfies the seven original accepted local edges at phases 0..6.
Source coefficient bounds and later widths follow from acceptance; no model, free-carry, or modular premise is added.
Consequently no width-four family satisfies all first-76 original cyclic edge acceptances.
All `19^4=130321` ordered initial seams are covered by kernel-checked finite cases and the existing terminal theorem.
`V3JunctionTail.Ports` supplies terminal 4/13; the exact original phase-0 boundary bridge is proved here.
The existing deterministic-successor proof is imported without duplicate `WidthControl` or `NextSeam` sources.
23 modules, 30 endpoints; public-path repository gate passed compilation, official kernel replay and axiom audits.
The single numerical discovery trial is separate from the complete Lean proof.
Root: [WidthFourExclusion.lean](../../../../lean/P196/SeamPeriod76/WidthFourExclusion/WidthFourExclusion.lean).
Details, TailDynamics/Ports attribution and verification: [report](../../../../reports/boundaries/seam-period-76/width-exclusions/width-four-first-seven-edges.md).
Other widths, an actual returning construction, the decimal conjecture, and the orbit of 196 remain unresolved.
