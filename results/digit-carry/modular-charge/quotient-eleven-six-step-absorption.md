# X07 quotient absorption by the sixth addition
- **LEAN-VERIFIED:** for q>0, q=2 modulo9, and every t>=6,11 divides F^t(q).
- Applies to both executable scalar maps in X07GuardBridge and X07QuotientMod11; their positive orbits are formally equal.
- The proof embeds each finite prefix at a sufficiently large odd exponent, then imports the existing ordinary-orbit six-step divisibility theorem.
- The exact canonical five-step source9*10^(h-1)-52, h>=5, can therefore occur only at scalar times t<6.
- The auxiliary exponent may depend on the chosen time; no fixed-exponent infinite decimal orbit is claimed.
- Lean: `lean/P196/Dynamics/RepunitQuotients/Mod11Absorption/Basic.lean`; registry: `lean/registry.d/dynamics/repunit-quotients/mod11-absorption/RepunitQuotientMod11Absorption.json`.
- Report: `reports/dynamics/repunit-quotients/all-time-scalar-mod11-invariant.md`.
