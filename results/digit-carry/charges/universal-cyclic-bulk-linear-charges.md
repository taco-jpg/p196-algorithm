# PaperBulkLinearCharges

**LEAN-VERIFIED.** Converts Agent3BulkLinearCharges's full classification for every base `b>=2`, spatial period `m>=1`, and modulus `M>=2`.
Independence from both formally variable carry streams is equivalent to weights `q_i=b^i*z mod M`, with `(b^2-1)z=(b^m-1)z=0 mod M`.
A complete duplicate-free enumeration has exactly `gcd(M,b^2-1)` classes for even `m`, and `gcd(M,b-1)` for odd `m`.
The update multipliers are `2` and `b+1`; both follow from literal cyclic `TStep` transitions and extend to arbitrary actual itineraries.
For decimal period48, there are 99 classes; their information is exactly ordinary sum mod9 and alternating sum mod11, and every class vanishes on every rec2 row.
An actual 192-step `1010...` charge return forces `99 | 54Q` and `Q=0 mod11`, reusing the existing multiplier arithmetic.
Scope: cyclic bulk and independent formal carries only; no physical-correlation classification, finite-centre boundary law, nonlinear invariant, centre-width exclusion, or decimal certificate.
Lean: `lean/P196/Periodic/Bulk/BulkLinearCharges/` (10 modules, 39 registered endpoints).
Registry: `lean/registry.d/periodic/bulk/bulk-linear-charges/BulkLinearCharges.json`.
Source and proof map: `reports/digit-carry/charges/universal-cyclic-bulk-linear-charges.md`.
