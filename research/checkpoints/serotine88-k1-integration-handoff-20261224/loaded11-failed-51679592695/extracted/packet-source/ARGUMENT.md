# Loaded-table Program adapter

Status: SOURCE_ONLY_UNCOMPILED. No Lean compiler, checker, proof replay, workflow or numerical search was invoked. The packet contains a complete proof attempt 和 an unexecuted full-type/axiom audit.

## Scope 和 exact inputs

The target module is `P196.K1WindowRetention.LoadedTables`. Its project import is accepted `P196.K1WindowRetention.Horizon`; the additional import is Lean core `Init.Data.Int.DivMod.Lemmas`. Existing Nat scan/step/horizon definitions remain byte-identical.

The original C++ reference is retained at `reference/kinkdfs_mask.cpp`, 5,347 bytes, SHA256 `289455f35f689c4f4eb331f987ae4fba51816c973ca5cd63e67ca2d95122ef76`, Git blob `e84723cbd3d0d0c4321701227a2d623895af86e6`. The adapter follows its loaded period, spatial period, signed boundary, base, growth, coefficient 和 incoming-carry tables; its original width/offset domain; its constructor; 和 its t0=0 lookup convention.

`LoadedLattice` uses positive natural p,m, unrestricted integer nB, base in 2..32, finite tables indexed by Fin p 和 Fin m, coefficient values in 0..2b−2, 和 binary growth/carry values. Natural codomains encode the loader's lower bounds. `SearchArgs` retains 1≤w, w+10<128, 和 0≤offset<2m. The nonnegative offset is represented as Nat. No physical-row or actual196 premise is hidden in either data structure.

A successful C++ parser execution is not derived merely from possession of the mathematical data. A future parser/representation refinement must supply the exact decoded state, dimensions, values 和 storage bounds.

## Signed index proof

For arbitrary integer x 和 positive natural m, define r = Int.tmod x m, then return r+m when r<0 和 r otherwise. The proof uses the existing Lean core conversion theorem:

```lean
Int.tmod_eq_emod :
  Int.tmod a b = a % b - if 0 ≤ a ∨ b ∣ a then 0 else b.natAbs
```

Euclidean remainder satisfies 0≤x%m<m. In the zero-correction case, r is nonnegative, so the original branch returns x%m. In the correction case, r=x%m−m<0, so adding m returns x%m. Applied to x−nB, the result establishes the literal spatial index, including arbitrary negative inputs. Fin construction uses the proved index bounds; it does not assume an in-range index.

The time index is exactly t%p. `loaded_lookup` exposes the actual table entries together with both index contracts.

## Exact constructor argument

Write D=2m>0, K=w+10, A=max(400,2nB+2K). The retained constructor is

```text
n = D * Int.tdiv (A + D - 1) D + offset.
```

A≥400 gives A+D−1≥0, without any sign restriction on nB. Existing `Int.tdiv_eq_ediv_of_nonneg` therefore identifies the literal truncating quotient with Euclidean division.

For q=(A+D−1)/D, the core division inequalities give

```text
A + D - 1 < D*q + D
D*q ≤ A + D - 1.
```

Integer discreteness then yields A≤Dq<A+D. Adding the original offset proves the exact rounding interval in `constructorInteger_bounds`. In particular n≥400, so conversion to Nat loses no information; `constructorLength_spec` states the full original expression after casting the resulting natural length back to Int.

No ceiling approximation replaces the constructor. Negative nB remains supported.

## All-time frame legality 和 geometry

`loadedProgram` supplies the actual base, free width, constructed length, indexed growth sequence 和 indexed cell/carry functions.

`loaded_frame_legal` derives its seven legal-frame fields directly from the loaded data at arbitrary Nat time t: base bounds, K bounds, growth bit, incoming bit, 和 bounds for the ten future required cells. The lookup indices are finite by construction. No future `FrameLegal` hypothesis remains.

The model length starts at n≥400 和 evolves by adding natural growth values. Induction gives initialLength≤lengthAt t. Since K<128, the complete K-cell window fits within ceil(lengthAt t/2). The exact constructor's additional A≥2nB+2K inequality gives nB≤anchor t, again with signed nB retained.

The anchor theorem is a coordinate bound. It does not prove that any periodic-table value equals a physical decimal coefficient.

## Conditional finite-horizon consumer

`loaded_feasible_of_concrete_continuation` applies the already accepted Nat retention theorem. The finite horizon H≥1, original `PrefixFits`, 和 SAME consecutive `ConcreteStep` hypotheses remain unchanged. Initial 和 future legal-frame conditions are discharged by `loaded_frame_legal`.

The conclusion gives feasible=true 和 a retained represented final window. It does not assume feasible=true, DFS success, a physical continuation's existence, or membership in the orbit of 196.

Table carry values being binary does not identify them with actual incoming decimal carries. Growth values being binary does not identify them with actual terminal carries. Both identifications remain part of the genuine physical continuation obligation, as does subsequent frozen-cell agreement.
Physical9 is decimal-specific; its composition requires L.base=10. The loaded-table adapter retains the original 2..32 range. The constructor also selects a particular representative length: transferring an arbitrary actual numeral length to that representative requires a separate same-clock length-congruence/periodic-table argument. Offset enumeration alone does not provide that transport.

## Selected endpoints

| Endpoint | Intended contribution |
|---|---|
| normalizedRemainder_eq_emod | Exact normalized truncating remainder |
| normalizedRemainder_bounds | Fin-index range |
| spatialIndex_spec | Signed x−nB coordinate lookup |
| constructorInteger_bounds | Exact original rounding interval |
| constructorLength_spec | Full constructor survives Int.toNat |
| loaded_lookup | Original time/table/spatial lookup |
| loaded_frame_legal | Legal frames at arbitrary time |
| loaded_length_lower | Length remains at least 400 |
| loaded_crop_room | Entire window fits in half-row |
| loaded_anchor_above_boundary | Anchor remains at or beyond signed nB |
| loaded_feasible_of_concrete_continuation | Loaded-state finite-H consumer |

The audit contains 11 complete intended theorem types 和 11 axiom requests. Every outer parameter, including implicit parameters 和 proof arguments, is explicitly applied by name. No lint suppression was added. Existential conclusion witnesses remain inside the result proposition.

## Exact inspected core APIs

The local Lean 4.19.0 source tree supplied the following definitions/theorems:

- `Int.tmod_eq_emod`, `Int.tdiv_eq_ediv_of_nonneg`: Init/Data/Int/DivMod/Lemmas.lean, SHA256 `ec0eec6851fe642b61d6f7ea662fc24112862fb63be27ed6ff7b5039aafff91d`.
- `Int.emod_nonneg`, `Int.emod_lt_of_pos`, `Int.lt_mul_ediv_self_add`, `Int.mul_ediv_self_le`: Init/Data/Int/DivMod/Bootstrap.lean, SHA256 `3ac8f308c6b4c12ed05b39d0987dcd91285e5b6fbbd210ec8e8cb6e85b20e919`.
- `Int.toNat_of_nonneg`, `Int.toNat_lt`, `Int.natAbs_ofNat`, `Int.le_max_left`, `Int.le_max_right`: Init/Data/Int/Order.lean, SHA256 `d0a57379bbf246a0b10898b8d72d9f6da0a0da593980c62f90b24c90221e696d`.

No core source was modified, compiled or replayed.

## Remaining obligations

Actual strict compilation, SAME-object official replay, full imported audit execution 和 independent evidence review remain necessary for the new module.

The unbounded integer model still needs C++ signed-arithmetic/storage refinement, parser/decoded-state binding, finite horizon/counter execution, prefix/offset coverage, applicable no-wrap reporting, SAME physical-table/carry/growth correspondence, 和 an actual196 entry/all-time argument. The existing accepted Nat packet, word40 verification, DFS16 verification 和 Physical9 verification retain their separate owners 和 scopes.

Root88 owns the adapter claim. The source author launched no native process, workflow, main mutation or external Serotine identity. Parent management handles the existing Library checkpoint.
