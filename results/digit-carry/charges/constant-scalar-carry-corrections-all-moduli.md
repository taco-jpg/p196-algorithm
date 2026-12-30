# PaperScalarCarryModuli

**LEAN-VERIFIED.** Converts Agent3ScalarCarryModuli's complete all-modulus theorem for the exact decimal period-8, spatial-period-48 rec2 rows.
For every `M >= 2`, a single scalar `alpha` satisfies all eight congruences `Q_t + alpha D_t = 0 (mod M)` iff `M | 99`; its only possible residue is zero.
The binary descending carries satisfy the actual cyclic schoolbook recurrence and are proved unique, rather than assumed to match a chosen reconstruction.
All three exact gcd witnesses and the two explicit Bezout identities are kernel-checked from the imported `K1Charges` data.
The stronger integer statement is `ScalarCorrection M alpha <-> M | 99 and M | alpha`, with no finite modulus cap.
Scope: this constant scalar, fixed `10^j`-weighted cyclic bulk ansatz only; no phase/spatial variation, nonlinear observable, centre-width exclusion, or decimal Lychrel certificate.
Lean: `lean/P196/Periodic/Bulk/ScalarCarryModuli/` (4 modules, 19 registered endpoints).
Registry: `lean/registry.d/periodic/bulk/scalar-carry-moduli/ScalarCarryModuli.json`.
Source and proof map: `reports/digit-carry/charges/constant-scalar-carry-corrections-all-moduli.md`.
