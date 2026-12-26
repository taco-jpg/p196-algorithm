# Adjacent-interface gcd moduli and actual multiband growth budgets
**Label: LEAN-VERIFIED**
Source: `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, Theorem A, completing the existing arbitrary-band carry/charge package.
Every original literal closed return with outer six-cycle label has period divisible6, overflow count divisible18, and overflow equal to twice the sum of signed gains.
The exact adjacent-interface moduli are `M_i=9/gcd(9,abs(delta_i))`, with both boundary moduli9.
Actual suffix residues imply `gcd(M_(j-1),M_j)` divides every individual signed gain; no charge or gain equation is assumed separately.
Distinct neighboring six-cycle labels give every interface and gain modulus in{3,9}; no restriction forbids repeated nonneighbors.
An explicit initial ordinary realization gives the original physical budget `2*Gamma<=m`.
Strict growth forces `Gamma>=18*ceil(sum(D_j)/9)` and `m>=36*ceil(sum(D_j)/9)`.
The general specialization is `m>=36*ceil(r/3)`; alternating residue classes give every gain>=9, `Gamma>=18r`, and `m>=36r`.
Two complementary six-cycle bands with both coordinates growing require `m>=72`.
Lean: `lean/P196/Bands/MultiBand/AdjacentModuli/` (3 modules,22 endpoints); registry: `lean/registry.d/bands/multi-band/adjacent-moduli/AdjacentModuli.json`.
Details: `reports/boundaries/multiband/adjacent-moduli-and-return-budgets.md`; no compatible safe return cycle or decimal Lychrel witness is supplied.
