# Independent static review: LengthTransport4

Status: SOURCE_ONLY_REVIEW; no Lean compiler, checker, replay, workflow, or finite numerical search was invoked. This report records a bounded source review, not kernel acceptance.

## Frozen inputs

| Input | SHA-256 |
| --- | --- |
| `LengthTransport.lean.txt` (11,855 bytes) | `eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa` |
| `LengthTransportImportedAudit.lean.txt` (2,540 bytes) | `3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2` |
| Imported `LoadedTables.lean.txt` | `01221bb6ec8633208270a7a36a4b4187db34dfa5674e6f74a3d6b0d6554598bb` |
| Accepted `Step.lean` | `5925e3fa838658b5a252370743ec3649666b9c1945b897e409cd385b2517ddc7` |
| Accepted `Horizon.lean` | `2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8` |

The candidate, imported audit, literal loaded definitions, accepted step controls, initial mask, run, 和 complete feasible definition were inspected. Producer sources were not modified.

## Finding

No concrete statement mismatch, circular equivalence premise, omitted original mask control, or source-level proof defect was identified in this bounded read. The candidate derives equality of the complete existing Nat `feasible` decision at the SAME clock from an initial-length residue modulo `2 * L.m`. It does not assume equality of transitions, runs, lookups, or feasible decisions.

`programAtLength` changes only `initialLength`. Base, width, growth, coefficient table, carry table, temporal phase, 和 spatial origin stay fixed. Thus the claim addresses the requested representative-length transport rather than an assumed physical periodic realization.

## Arithmetic chain

1. `constructor_offset_residue` uses the frozen constructor's exact Int representation. Its multiple of `2m` vanishes modulo `2m`; `SearchArgs.offsetUpper` gives the final representative. The proof does not replace truncating division with an unproved rounding formula.
2. The common growth increment preserves length residue at each clock. Divisibility `2 ∣ 2m` then gives source parity equality.
3. Writing `n = 2 * (m * (n / (2*m))) + n % (2*m)` proves the residue of `halfLength n = (n+1)/2`. The odd boundary remainder `2m-1` is covered by this exact division identity.
4. Nat-to-Int remainder conversion is definitional for nonnegative casts. Subtracting the common window width gives anchor residue equality. Adding each arbitrary signed relative coordinate, then subtracting unrestricted signed `nB`, gives identical spatial indices.
5. Both loaded coefficient 和 loaded carry lookups follow from those identical indices at the same time. This uses the supplied tables as mathematical functions; it does not identify table carry with an ordinary word's actual incoming carry.
6. `L.gamBit` restricts growth to zero or one. Existing accepted `halfShift_zero`, `halfShift_odd_growth`, 和 `halfShift_even_growth` discharge the parity-to-selector shift step.

## Coverage of the complete decision

| Existing control | Treatment in candidate |
| --- | --- |
| Current boundary carry | Derived from `same_clock_geometry` at relative coordinate zero |
| Required next row | Function equality derived at clock `t+1`, at every Nat index |
| Upward / downward scans | Original `maskUp` / `maskDown` definitions retained; equal carry, masks, width, base, 和 source parity |
| Zero/one growth selectors | Original `leftSource` / `rightSource`; equal half-shift 和 source parity |
| Odd-centre source seam | Original `isOdd length` branch in `rightSource` retained |
| Unconditional first two inserts | Original `rawNextMask` branches for indices zero 和 one retained |
| Frozen intersection test | Original `latticePass` condition `2 ≤ j ∧ j < 10` retained |
| Target centre filter / rejection | Original `nextMask` 和 `oneStep` target-parity checks retained |
| Initial frozen / assigned / free masks | Original `initialRaw` retained, including the exact ten-cell frozen prefix |
| Initial centre filter / rejection | Original `initialMask` 和 `feasible` guard retained |
| Full horizon | Induction on the existing `run`; both failure 和 success branches, including horizon zero |

The `oneStep_eq_of_parity` proof expands the unchanged controls into expressions with equal arguments. It does not substitute a reduced transition specification. The run induction rewrites the actual step result before splitting `none` / `some`. The final feasible proof also transports the initial rejection guard, so it is stronger than equality of successful recursive runs alone.

## Imported contract check

A bounded text comparison matched all four full expected headers to their actual producer headers modulo whitespace. Every declaration parameter is supplied explicitly by name to the same fully qualified theorem, in the displayed declaration order. There are exactly four corresponding `#print axioms` commands.

| Endpoint | Explicit parameter order |
| --- | --- |
| `constructor_offset_residue` | `L A` |
| `same_clock_geometry` | `L A N M hres t` |
| `feasible_eq_of_length_residue` | `L A N M assigned H digits hres` |
| `feasible_eq_constructor_representative` | `L A N assigned H digits hres` |

The geometry conclusion's remaining `∀ z : Int` uses `z` in every stated relative lookup. The previous unused outer-parameter audit pattern is absent. This is a structural check, not an executed Lean lint result.

## Lean API review 和 remaining verification

The author supplied retained exact Lean 4.19 source signatures, without a new fetch. Their directions match the uses:

- `Int.emod_sub_cancel_right i` states equality after common subtraction iff equality before subtraction; the candidate correctly uses `.2` twice.
- `Int.add_emod_eq_add_emod_right i H` accepts the common summand before the residue proof.
- `Int.add_mul_emod_self_left a b c` reduces `(a+b*c)%b`.
- `Int.ofNat_emod` has a literal `rfl` proof, supporting both Nat-to-Int remainder conversions.
- `Nat.add_mul_div_left x z (y := 2) H` divides `x+2*z`; the explicit divisor removes the earlier metavariable concern.
- `Nat.add_mul_mod_self_left x y z` reduces the remaining added multiple.

Retained Int source pins: `Init/Data/Int/DivMod/Bootstrap.lean` SHA `3ac8f308c6b4c12ed05b39d0987dcd91285e5b6fbbd210ec8e8cb6e85b20e919`; `Init/Data/Int/DivMod/Lemmas.lean` SHA `ec0eec6851fe642b61d6f7ea662fc24112862fb63be27ed6ff7b5039aafff91d`. The Nat division source hash was not retained; no pin is asserted. These are peer-retained source excerpts, not a fresh independent reconstruction of the full core files.

No elaboration outcome is available for this candidate or its frozen LoadedTables dependency. The `change` reductions, `simp only` congruence proofs, recursive match proof, complete imported audit, 和 axiom outputs must still pass the designated verification route. No source repair is requested on the basis of this review.

## Exact boundary of the result

The final statement ranges over arbitrary natural `N`, `assigned`, `H`, 和 digit functions in the abstract Nat decision, subject to `N % (2*m) = offset`. Arbitrary `N` does not inherit the constructor representative's lower length or physical crop-room bounds. That does not invalidate decision equality; those bounds must remain separate when extracting an ordinary trajectory.

This candidate does not establish parsing, machine arithmetic or storage safety, count no-wrap, a DFS leaf's existence, physical coefficient/carry agreement, a SAME ordinary continuation, or orbit196 entry. The ordinary incoming carry 和 future periodic lattice agreement remain independent proof obligations. P196 remains unresolved.
