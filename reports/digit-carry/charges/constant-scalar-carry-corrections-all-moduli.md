# Constant scalar carry corrections on rec2: every modulus

## Source and theorem

This package formalizes the complete mathematical claim in `reports/digit-carry/covariance/scalar-carry-moduli.md` and `results/digit-carry/covariance/scalar-carry-moduli.md`. The data are the eight decimal rec2 coefficient rows of spatial width 48 and overflow word `10101010`, imported directly from the already registered `K1Charges.W2`, `A2`, and `gam`.

For each row let

\[
Q_t=\sum_{j=0}^{47}10^jW_t[j],\qquad
D_t=\sum_{j=0}^{47}10^jd_t[j],
\]

where `d_t` is its actual periodic binary descending carry. The public theorem `scalar_correction_iff` proves, for arbitrary integer representatives,

\[
\bigl(\forall t<8,\ M\mid Q_t+\alpha D_t\bigr)
\quad\Longleftrightarrow\quad M\mid99\ \land\ M\mid\alpha.
\]

`residue_correction_iff` expresses the same classification for `alpha : Fin M`: the canonical residue is literally zero. `all_moduli` gives existence exactly when `M | 99` for every natural modulus `M >= 2`. The integer proof is not limited to a finite range of moduli.

## Actual carry semantics

`DescendingCarry w d` requires every carry to be 0 or 1 and requires the exact cyclic recurrence

\[
d_{j-1}=[w_j+d_j\ge10],\qquad j\pmod {48}.
\]

The stored carry recurrence is extracted from `K1Charges.rec2_bulk_step_consistent`; it is not introduced as a new unchecked data premise. Every source row is bounded by 18 and has a nonnine coefficient at index 0. That coefficient forces the carry at index 47 independently of the incoming bit. Determinism then propagates the equality through all 48 positions, proving uniqueness among every binary periodic carry solution.

Consequently `actual_correction_iff` accepts any family of length-48 lists satisfying the literal binary recurrence. It proves their equality with the selected source carries internally before applying the classification. There is no requirement that the caller assume the reconstructed carries or their weighted sums are correct.

## Exact certificates and unbounded elimination

Define `minor i j = Q_i D_j - Q_j D_i`. The following source witnesses are all evaluated from the imported rows and carries inside Lean's kernel:

| Witness | Exact result |
| --- | --- |
| `gcd(Q_0,...,Q_7)` | 99 |
| `gcd(minor 0 1, minor 1 2)` | 99 |
| `gcd(D_0,D_2)` | 1 |

The `Certificates` module also contains explicit integer Bezout multipliers giving 99 from the two minors and 1 from `D_0,D_2`. These are independently kernel-checked equalities, not assumptions inferred from printed program output.

If a scalar correction exists, multiplying and subtracting its phase equations makes both minors divisible by `M`. Their Bezout identity forces `M | 99`. The already verified zero charges modulo 99 then make every `Q_t` divisible by `M`; subtracting them leaves `M | alpha D_t`. The carry Bezout identity forces `M | alpha`. Conversely these two divisibilities immediately imply all eight equations.

## Modules and verification

| Module | Role |
| --- | --- |
| `Data` | Exact data imports, actual recurrence extraction, bounded rows, and uniqueness of descending carries |
| `Certificates` | Three exact gcd witnesses, two Bezout identities, and reuse of the existing charge divisibility theorem |
| `Arithmetic` | General integer minor elimination and Bezout cancellation |
| `Main` | Every-modulus existence and uniqueness, canonical residues, and the arbitrary actual-carry bridge |

All four modules compile under Lean 4.19.0. The nineteen registered endpoint axiom reports contain only permitted axioms. The proof adds no copied rec2 table, no finite modulus search, and no assumed matrix-rank or determinant consequence.

The result concerns a single phase-independent scalar multiplying the descending-carry charge, with the fixed weights `10^j`. It does not restrict phase-dependent scalars, spatial carry weights, observables using both carry streams, nonlinear invariants, finite-centre dynamics, periodic centre widths, or ordinary decimal Lychrel existence.
