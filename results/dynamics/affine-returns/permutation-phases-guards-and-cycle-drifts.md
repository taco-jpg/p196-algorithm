# Full permutation return phases, guards, and cycle drifts

**LEAN-VERIFIED.** REPORT_205 C.1 and REPORT_215 §6's global-permutation cycle classification.
Every finite coordinate permutation has a derived positive common order p.
The actual affine iteration satisfies `F^(p*k+s)(x)=P^s*x+d_s+k*V`, with `P*V=V`, from time zero.
Every signed polyhedral guard holds forever iff its first p phases hold and its drift is nonnegative.
Each coordinate tends to infinity iff its drift is positive.
Least individual cycle lengths exist and give `V_i=(p/ell)*sum_cycle(b)` with distinct cycle vertices.
Positive cycle sums give divergence, zero gives periodicity, and negative gives eventual descent below every threshold.
Ordinary uniform return corollaries recover every sampled numeric state; a supplied local intermediate-step property extends to all times.
Scope: global permutation matrices, arbitrary finite dimensions and integral offsets; no assumed affine stride.
No least global order, concrete guard certification, automatic palindrome avoidance, or decimal Lychrel instance is claimed.
Lean: `lean/P196/Periodic/AffineReturns/PermutationReturns/`; registry: `lean/registry.d/periodic/affine-returns/permutation-returns/PermutationReturns.json`; details: `reports/dynamics/affine-returns/permutation-phases-guards-and-cycle-drifts.md`.
