# N76BoundaryControlCoverage — homogeneous LEFT6 carry coverage
Label: LEAN-VERIFIED; the claim is an actual-carry implication, not an exclusion.
Scope: the fixed original N76AssemblyMod11 fixture, each phase t<76.
An accepted edge plus the pinned homogeneous LEFT6 prefix forces the actual high carry at s=floor(10*t/76).
It also forces the actual carry at s-neutralRun(t), the historical extra fixed endpoint.
The neutral run is 1 only at phases 19, 26, 68; the cut is in range.
The local endpoints assume no seam width, right control, independent carry, model equation, or solver result.
The width 18 LEFT6/RIGHT5 Shape corollary gives the implication at all 76 phases.
Historical numerical UNSAT and CNF-coverage caveats remain separate; no physical exclusion is inferred.
One Lean module, five endpoints: [source](../../../../lean/P196/SeamPeriod76/BoundaryControlCoverage/Coverage.lean).
Statement, prior-control attribution and verification: [report](../../../../reports/boundaries/seam-period-76/moving-cut-controls/actual-left-six-carry-coverage.md).
Public-path gate: one build, one independent kernel replay, five endpoint audits, ALL CHECKS PASSED.
Unrestricted N76 and the global ordinary-decimal conjecture remain unresolved.
