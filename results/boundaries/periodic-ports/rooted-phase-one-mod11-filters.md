# Exact phase-one modulo-11 filters for checked rooted edges

**LEAN-VERIFIED.** Two necessary output-prefix residues follow directly from the existing `LatticeBand.ledgeOK` checker.
For arbitrary `B0` and `B1` of length 64, the accepted edge `[18,12,6,6,12,18]`, `rho=0`, to `[18,12,9,12,9,12]` forces `alternatingSum B1 % 11 = 2`.
The accepted edge `[10,10,4]`, `rho=2`, to `[5,2,5]` forces `alternatingSum B1 % 11 = 7` under the same width hypotheses.
Endpoints: `RootedPhaseOneMod11.r6_phase_one` and `RootedPhaseOneMod11.v3_phase_one`.
These exact applications reuse `Agent2Exterior.normalize_alternating_mod11` and `LatticeBand.pairs_tm`; the underlying modular law is existing work.
The accepted-edge hypothesis includes the complete checker, with no assumed output congruence or separately assumed growth bit.
Scope: necessary constructive-search filters only; no SAT-to-checker theorem, accepted-edge instance, closed cycle, or decimal Lychrel witness.
Lean: `lean/P196/Boundaries/PeriodicCaps/RootedPhaseOneMod11/PhaseOne.lean`; registry: `lean/registry.d/boundaries/periodic-caps/rooted-phase-one-mod11/RootedPhaseOneMod11.json`.
Proof map and scope: `reports/boundaries/periodic-ports/rooted-phase-one-mod11-filters.md`.
