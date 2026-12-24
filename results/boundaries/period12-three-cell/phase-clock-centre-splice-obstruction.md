# Q01TStarCentreSymmetryGate

**PAPER PROOF.** The exact T* U3 bulk map sends every one of the 30 charge-zero rows around a 120-step gamma=(1000)^30 phase cycle; each row's carry-reset value tau_U is 0 at 60 phases and 1 at 60 phases.

A palindromic centre C can preserve the bulk complement-reflection carry law only if C has odd length, its non-9 coefficient types alternate low/high, and its central coefficient is low when tau_U=1 and high when tau_U=0. Even-length C cannot preserve this law at any phase.

**Corollary:** no single phase-independent centre can preserve complementary carry reflection through all T* phases. Even if the centre changes by phase, preserving the law on every odd-centre phase requires at least 33 low/high midpoint-class switches per 120 steps. A centre collar that breaks the symmetry remains possible; this is not a general no-go for decimal certificates.

Proof and exact formulas: reports/boundaries/period12-three-cell/phase-clock-centre-splice-obstruction.md. Reproduce: python3 calculation/digit-carry/carries/reflection-and-clock-growth/tstar_phase_center_gate.py. Controls passed: 1,440 canonical-integer phase/U checks, the 30-state 120-step clock with 33/34 midpoint-class switches, and 419,920 centre/carry cases. No full T* return or Lychrel number is claimed.
