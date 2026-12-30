# The decimal regular family has no uniform fixed-time return
**Label: LEAN-VERIFIED**
Source: `reports/obstructions/decimal-regular-family/base-arithmetic-and-template-paper.md` §2, including the sharper bound in §2.4.
For every `m>=1`, `r>=max(20,2*m-22)`, and `s>=2`, the actual ordinary `m`th iterate of `W_r` differs from `W_s`.
Here `W_r=11*10^r*(10^(r+2)-1)`; the unchanged original `Lychrel196.orbit` endpoint is included.
The stronger source bound `max(20,2*m-23)` is also proved.
All sixteen literal digit transitions, every actual carry bit, canonicality, and the sixteenth-step polynomial identity are formalized for all `r>=20`.
Actual carrying preserves the zero-column interval `[8+h,r-h)` after time `16+h`, with arbitrary overflows.
The target profiles have only isolated zeros; early times 1 through 15 have nonzero units.
Fixed-time return parameters are bounded, so a fixed growing return cannot hold on any unbounded parameter set.
Scope: this specific family; time depending on the initial parameter, other templates, and decimal Lychrel existence remain outside the theorem.
Lean: `lean/P196/Periodic/UniformFamilies/RegularNoReturn/` (7 modules, 24 endpoints); registry: `lean/registry.d/periodic/uniform-families/regular-no-return/RegularNoReturn.json`.
Details: `reports/obstructions/decimal-regular-family/fixed-time-no-return-formalization.md`.
