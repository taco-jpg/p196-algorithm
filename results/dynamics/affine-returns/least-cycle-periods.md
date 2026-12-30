# Least cycle lcm and exact ordinary return guards
**LEAN-VERIFIED** — `REPORT_215.md` Section 6 and `REPORT_205.md` Theorem C.1 least-period completion.
The finite lcm of exact least cycle lengths divides a time exactly when every cyclic vertex returns; it is positive and least.
For conserved matrices and every t>=r, the actual matrix identity A^(t+p)=A^t holds exactly when that lcm divides p.
The lcm is therefore the least positive eventual matrix period, with necessity proved from actual cyclic matrix columns.
For a global permutation, its lcm is the true least order of the original linear action.
The exact affine phase, drift, cycle-sum and signed finite-guard statements now use the derived least period.
General conserved matrices retain the r-step transient and full matrix-power drift; permutations use phases from time zero.
Actual ordinary UniformReturn bridges recover every sampled numeric iterate and supplied intermediate-step safety from finite guard data.
Scope: no claimed least period for a special affine point orbit, no concrete safety guard or decimal Lychrel instance.
Lean: `lean/P196/Periodic/AffineReturns/LeastCyclePeriods/`; registry: `lean/registry.d/periodic/affine-returns/least-cycle-periods/LeastCyclePeriods.json`.
Details: `reports/dynamics/affine-returns/least-cycle-periods.md`.
