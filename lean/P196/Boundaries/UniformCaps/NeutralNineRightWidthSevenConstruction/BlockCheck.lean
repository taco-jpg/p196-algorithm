import P196.Boundaries.UniformCaps.NeutralNineRightWidthSevenConstruction.RootCheck

/-!
A conditional certificate interface for one fixed leading pair of the
seven-cell construction family. No concrete block result is proved here.
The physical return checks are shared by the two prescribed carry streams.
A positive root continues to use the existing literal checkRoot equality.
-/
namespace NeutralNineRightWidthSevenConstruction.BlockCheck

open NeutralNineRightFiniteSearch
open NeutralNineRightFiniteSearch.Converse
open NeutralNineRightWidthFour (inlet)
open NeutralNineCap

set_option autoImplicit false
set_option Elab.async false

/-- The signed alternating residue of the full seven-cell free RIGHT root.
Int remainder retains negative signed sums without truncated Nat subtraction. -/
def alternatingResidue (a b q e d u : Nat) : Int :=
  ((a : Int) - (b : Int) + (q : Int) - (e : Int) +
    (d : Int) - (u : Int) + 4) % 11

/-- One physical return check, followed by the two complete prescribed inlet
histories. All 228 edges and the identical final root are retained. -/
def checkEither (A : List Nat) : Bool :=
  @decide
    (A.length = 7 ∧
      follows A.length 228 0 A = true ∧
      rows A 228 = A ∧
      ((∀ t : Fin 228, inlet (rows A t.val) t.val = fixedCarry 0 t.val) ∨
       (∀ t : Fin 228, inlet (rows A t.val) t.val = fixedCarry 2 t.val)))
    (by infer_instance)

private theorem checkedEither (A : List Nat) :
    checkEither A = true ↔ checkRoot 0 A = true ∨ checkRoot 2 A = true := by
  simp only [checkEither, checkRoot, decide_eq_true_eq, RootCertificate]
  constructor
  · rintro ⟨hw, hf, hclose, hports⟩
    rcases hports with hzero | htwo
    · exact Or.inl ⟨hw, hf, hclose, hzero⟩
    · exact Or.inr ⟨hw, hf, hclose, htwo⟩
  · rintro (hzero | htwo)
    · exact ⟨hzero.1, hzero.2.1, hzero.2.2.1, Or.inl hzero.2.2.2⟩
    · exact ⟨htwo.1, htwo.2.1, htwo.2.2.1, Or.inr htwo.2.2.2⟩

/-- Short-circuit nested finite checks avoid constructing a product list.
The cheap signed-residue filter precedes every physical root check.
This definition alone asserts no negative result for any leading pair. -/
def blockRejects (a b : Nat) : Bool :=
  (List.range 19).all fun q =>
    (List.range 19).all fun e =>
      ([1, 3, 5, 10, 12, 14] : List Nat).all fun d =>
        ([1, 10] : List Nat).all fun u =>
          if alternatingResidue a b q e d u = 1 then
            !(checkEither [a, b, q, e, d, u, 4])
          else true

/-- A proved block result rejects exactly the specified root family and
offset union. The complete block equality is an explicit premise. -/
theorem rejected_block_checkRoot_false
    (a b q e d u offset : Nat)
    (hblock : blockRejects a b = true)
    (hq : q < 19) (he : e < 19)
    (hd : d ∈ ([1, 3, 5, 10, 12, 14] : List Nat))
    (hu : u ∈ ([1, 10] : List Nat))
    (hres : alternatingResidue a b q e d u = 1)
    (hoffset : offset = 0 ∨ offset = 2) :
    checkRoot offset [a, b, q, e, d, u, 4] = false := by
  unfold blockRejects at hblock
  have hqcheck := (List.all_eq_true.mp hblock) q (List.mem_range.mpr hq)
  have hecheck := (List.all_eq_true.mp hqcheck) e (List.mem_range.mpr he)
  have hdcheck := (List.all_eq_true.mp hecheck) d hd
  have hucheck := (List.all_eq_true.mp hdcheck) u hu
  have hneg : Bool.not (checkEither [a, b, q, e, d, u, 4]) = true := by
    simpa only [if_pos hres] using hucheck
  cases hroot : checkRoot offset [a, b, q, e, d, u, 4] with
  | false => rfl
  | true =>
    have heither : checkEither [a, b, q, e, d, u, 4] = true := by
      apply (checkedEither [a, b, q, e, d, u, 4]).mpr
      rcases hoffset with hzero | htwo
      · subst offset
        exact Or.inl hroot
      · subst offset
        exact Or.inr hroot
    simp [heither] at hneg

/-- Eliminate an actual returning RIGHT function with this root, rather than
only a simulated path. The exact converse interface supplies all 228 checks
and the true 227-to-0 closing equality under the SAME prescribed carry. -/
theorem rejected_block_no_returning
    (a b q e d u offset : Nat) (R : Nat → List Nat)
    (hblock : blockRejects a b = true)
    (hq : q < 19) (he : e < 19)
    (hd : d ∈ ([1, 3, 5, 10, 12, 14] : List Nat))
    (hu : u ∈ ([1, 10] : List Nat))
    (hres : alternatingResidue a b q e d u = 1)
    (hoffset : offset = 0 ∨ offset = 2)
    (hroot : R 0 = [a, b, q, e, d, u, 4]) :
    ¬ ReturningNeutralRightCap (fixedCarry offset) R := by
  intro hR
  have hcertificate :
      RootCertificate (fixedCarry offset) [a, b, q, e, d, u, 4] := by
    simpa only [hroot] using certificate_of_returning (fixedCarry offset) R hR
  have hchecked : checkRoot offset [a, b, q, e, d, u, 4] = true := by
    simpa only [checkRoot, decide_eq_true_eq] using
      (show [a, b, q, e, d, u, 4].length = 7 ∧
        RootCertificate (fixedCarry offset) [a, b, q, e, d, u, 4] from
        ⟨rfl, hcertificate⟩)
  have hrejected := rejected_block_checkRoot_false
    a b q e d u offset hblock hq he hd hu hres hoffset
  rw [hrejected] at hchecked
  cases hchecked

#print axioms rejected_block_checkRoot_false
#print axioms rejected_block_no_returning
end NeutralNineRightWidthSevenConstruction.BlockCheck
