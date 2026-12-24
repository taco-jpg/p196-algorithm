# Independent affine ordinary returns: conserved width and permutations

**LEAN-VERIFIED.** REPORT_215 §6 (32)/(34) and REPORT_205 Theorem C.
Exact ordinary numeric returns on a complete independent orthant force `A >= 0`, `w^T A = w^T`, and `0 <= w^T b <= m`.
The physical width bound is proved from canonical schoolbook iterates; it is not a matrix hypothesis.
Unboundedness of every returned coordinate forces an explicit weight-preserving permutation of `Fin r`.
Guarded affine iterations equal the sampled ordinary numeric orbit at every return time.
Diagonal-output unboundedness gives the same conclusion; ordered persistence forces `A = I` and a translation.
Mirrored weights two give a standard basis vector in every column without any growth assumption.
Scope: arbitrary finite dimension and signed integral offsets; no finite parameter cap or assumed permutation form.
Companion coverage: [PaperAffineDynamics](conserved-graph-and-finite-guards.md) proves the transient graph/power classification, general finite polyhedral guard iff and controls; [PaperPermutationReturns](permutation-phases-guards-and-cycle-drifts.md) proves the sharper global-permutation guard and cycle-drift iff.
No palindrome-avoidance construction or decimal Lychrel certificate is claimed.
Lean: `lean/P196/Periodic/AffineReturns/AffineRuns/`; registry: `lean/registry.d/periodic/affine-returns/affine-runs/PeriodicAffineReturnsAffineRunsAffineRuns.json`.
