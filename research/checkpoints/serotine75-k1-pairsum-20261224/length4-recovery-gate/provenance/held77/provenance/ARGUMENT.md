# Same-clock representative-length transport

Status: SOURCE_ONLY_UNCOMPILED. The complete source attempt 和 four full imported contracts are preserved. No compiler, checker, replay, workflow or finite numerical search was invoked.

The module is `P196.K1WindowRetention.LengthTransport`. It imports frozen `LoadedTables` source01221bb6, which remains uncompiled, 和 core `Init.Data.Nat.Dvd`. Accepted scan/step/horizon sources are reused unchanged.

## Final intended claim

```lean
theorem feasible_eq_constructor_representative
    (L : LoadedLattice) (A : SearchArgs L) (N assigned H : Nat) (digits : Row)
    (hres : N % (2 * L.m) = A.offset) :
    feasible (programAtLength L A N) assigned H digits =
      feasible (loadedProgram L A) assigned H digits
```

`programAtLength` changes exactly initialLength in the SAME loaded Program. Base, free width, clock, growth sequence, coefficient table 和 carry table remain identical.

The claim gives equality of the complete Nat feasibility decision. No oneStep equality, run equality, feasibility equality or acceptance condition occurs as a hypothesis. The sole extra arithmetic premise is the stated length residue. All original loaded-data 和 search-argument fields remain explicit in their structures.

The theorem covers arbitrary natural assigned counts, horizons 和 digit functions as mathematical inputs. In particular H=0 is included in the functional equality. It does not claim that unchecked values constitute accepted C++ inputs.

## Constructor residue

The frozen constructor specification gives, over Int,

```text
n = D*q + offset,       D = 2*m,
q = Int.tdiv (max(400,2*nB+2*K) + D - 1) D.
```

Reduction modulo D eliminates its exact integer multiple. SearchArgs.offsetUpper gives 0≤offset<D, so the remainder is exactly offset. The argument does not approximate the constructor, impose nB≥0, or replace q by an assumed quotient.

The proof reuses the existing full constructor specification; the earlier rounding 和 nonnegativity proof is not repeated.

## Same-clock length evolution

At arbitrary time t, both Programs add the SAME loaded growth value gam[t%p]. Induction 和 Nat.add_mod therefore preserve congruence modulo 2m.

Since 2 divides 2m, reducing the common residue again modulo 2 gives equality of source parity. The same argument applies at the next time; the transition helper also derives target parity directly from source parity 和 the SAME growth value.

No comparison between different temporal phases is asserted.

## Half-length 和 anchor congruence

For arbitrary natural n, write n=2m*q+r with r=n%(2m). The exact identity is

```text
ceil(n/2) = m*q + ceil(r/2).
```

The source uses the original halfLength=(n+1)/2 throughout. It rewrites n+1=(r+1)+2*(m*q), applies the existing division-by-two identity, then removes the m*q multiple modulo m. The odd boundary r=2m−1 is retained: ceil(r/2)=m, so its residue is zero.

Consequently, equal length residues modulo 2m imply equal halfLength residues modulo m. Casting the natural equality to Int 和 subtracting the SAME window width gives

```text
anchor_N(t) % m = anchor_M(t) % m.
```

Adding any common signed relative coordinate preserves this congruence. Subtracting the SAME unrestricted signed nB preserves it again. Frozen spatialIndex_spec identifies the normalized truncating lookup with exactly that Euclidean remainder. Fin.ext then gives equality of the actual table indices, hence equality of both coefficient 和 carry lookups.

The argument works in either ordering of N 和 M. No lower bound relative to the constructor, no nonnegative anchor assumption, 和 no subtraction of natural lengths is used.

## Complete transition equality

The private transition helper compares the existing Frame values with the SAME base, width, growth, incoming carry 和 required-row function.

For binary growth, existing accepted halfShift_zero, halfShift_odd_growth 和 halfShift_even_growth show that source parity determines the center shift. This discharges the remaining length dependence in leftSource 和 rightSource.

The proof unfolds the existing oneStep control definitions:

- Both ascending 和 descending mask scans retain their original functions.
- The descending seam depends on the SAME source parity.
- Both selectors retain the original growth branch 和 indices.
- The q0/q1 insertions remain unconditional.
- The frozen-cell intersection test remains unchanged.
- The successor center mask 和 rejection guard retain the SAME target parity.

After the derived control 和 lookup equalities are substituted, the full expressions are identical. No replacement transition relation is introduced, 和 mask soundness is not reproved.

## Initialization 和 recursion

At time zero, currentCell equality gives identical ten frozen masks. Assigned digits 和 remaining full masks use identical inputs. Source parity 和 window width give the same initial center restriction.

An induction on H transports the complete run result on any common input Row. The induction compares the actual oneStep result, preserving both none 和 some branches. The full initial-mask equality 和 run equality then establish feasible equality, including its initial parity rejection.

The final constructor-representative endpoint combines the general two-length decision theorem with constructor_offset_residue. The updated record at the constructor length is definitionally the original loadedProgram.

## Four selected endpoints

| Endpoint | Complete intended role |
|---|---|
| constructor_offset_residue | Literal constructor has its exact selected offset modulo2m |
| same_clock_geometry | All-time length residue, parity, anchor residue 和 actual indexed lookups |
| feasible_eq_of_length_residue | Complete feasibility equality for two congruent initial lengths |
| feasible_eq_constructor_representative | Requested arbitrary-N to original representative reduction |

The imported audit supplies four full intended types 和 four axiom requests. Every outer parameter, including the residue proof, is explicitly applied by name. The quantified relative coordinate in the geometry conclusion remains inside that conclusion. No lint suppression was added.

## Verification 和 remaining boundaries

Frozen LoadedTables11 remains unchanged. Both its actual acceptance 和 this module's strict compile/SAME-object replay/full imported audit remain pending.

Proof scripts were stabilized before freeze: the division-by-two core lemma explicitly receives y=2 before its decidable positivity proof; the length-evolution 和 successor-parity arguments use bounded, explicitly instantiated Nat.add_mod rewrites. Definitions 和 all four intended theorem types remain unchanged.

The transport concerns a fixed table model with one clock. It does not identify complete decimal numerals or their orbits, assert that physical rows agree with the loaded tables, identify table bits with actual decimal carries/growth, certify C++ arithmetic/storage/execution, demonstrate completed offset/prefix enumeration, or eliminate UInt64 wrap.

Composing with Physical9 still requires decimal base10, an actual canonical row, sufficient physical crop room, the original prefix, SAME table/carry/growth agreement, 和 the genuine continuation premises. The new reduction removes the model's representative-length gap when those premises are supplied. The original196 entry 和 all-time argument remain separate.

Root88 owns the precise transport claim. Source files remain outside the verified tree, pending a designated verifier 和 reviewed gate.
