import P196.Agent104P620Witness.ActualPrefix

/-!
A fixed admissible eleven-column word refutes nongrowing inference from
the image prefix [10,3,12,9,0]. This is a generic column-word counterexample.
It asserts no membership in the actual orbit of 196 and no global conclusion.
The source is prepared for independent review and later strict execution.
-/
namespace LowZeroForwardCounterexample

open DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def sourceColumns : Nat → Nat
  | 0 => 9
  | 1 => 13
  | 2 => 8
  | 3 => 10
  | 4 => 9
  | 5 => 0
  | 6 => 9
  | 7 => 10
  | 8 => 8
  | 9 => 13
  | 10 => 9
  | _ => 0

private theorem index_eleven {i : Nat} (hi : i < 11) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by
  omega

theorem source_admissible : Admissible 11 sourceColumns := by
  refine ⟨by decide, by decide +kernel, ?_, ?_, ?_⟩
  · intro i hi
    rcases index_eleven hi with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro i hi
    rcases index_eleven hi with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro i hi hcentre
    have heq : i = 5 := by omega
    subst i
    decide +kernel

theorem source_grows_with_image :
    DecimalDigits.carry sourceColumns 11 = 1 ∧
      wordPrefix (nextColumns sourceColumns 11) 5 = [10,3,12,9,0] := by
  constructor <;> decide +kernel

theorem nongrowing_forcing_is_false :
    ¬ (∀ (q : Nat → Nat) (K c : Nat),
      Admissible K q → 5 ≤ K → c ≤ 1 →
      wordPrefix (nextColumns q K) 5 = [10,3+9*c,12,9,0] →
      DecimalDigits.carry q K = 0) := by
  intro h
  have hzero := h sourceColumns 11 0 source_admissible
    (by decide) (by decide) source_grows_with_image.2
  have hone := source_grows_with_image.1
  omega

#print axioms source_admissible
#print axioms source_grows_with_image
#print axioms nongrowing_forcing_is_false

end LowZeroForwardCounterexample
