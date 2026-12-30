import Std

/-! SOURCE_ONLY_UNCOMPILED. Scalar carry-equation witnesses only:
no full admissibility, canonical digit realization, or actual196 occurrence. -/
set_option autoImplicit false
namespace P196.Research.Counterexamples.NineCorridorFreeBits

def LocalPorts (uBack uBackNext r rBackNext q : Nat) : Prop :=
  uBack ≤ 1 ∧ uBackNext ≤ 1 ∧ rBackNext ≤ 1 ∧ r ≤ 18 ∧ q ≤ 18 ∧
  (9 : Nat) + 10 * (1 + 0) = 2 * 9 + 1 + 0 ∧
  r + 10 * (1 + uBack) = 2 * 9 + 1 + uBackNext ∧
  q + 10 * (0 + 0) = 2 * r + uBack + rBackNext ∧
  (10 : Nat) * 1 ≤ 9 + 1 ∧ (9 : Nat) + 1 ≤ 10 * 1 + 9 ∧
  (10 : Nat) * 0 ≤ 9 + 0 ∧ (9 : Nat) + 0 ≤ 10 * 0 + 9 ∧
  10 * uBack ≤ 9 + uBackNext ∧ 9 + uBackNext ≤ 10 * uBack + 9 ∧
  10 * 0 ≤ r + uBack ∧ r + uBack ≤ 10 * 0 + 9 ∧
  10 * 0 ≤ r + rBackNext ∧ r + rBackNext ≤ 10 * 0 + 9 ∧
  uBack + 0 ≤ 1

def QToSPorts (rBackNext qNow sNow : Nat) : Prop :=
  rBackNext ≤ 1 ∧ qNow = 1 + rBackNext ∧
  (9 : Nat) + 1 = 10 ∧ qNow + 1 < 10 ∧
  (9 : Nat) + 0 < 10 ∧ qNow + 0 < 10 ∧
  (4 : Nat) + 10 * (1 + 1) = 9 + 14 + 1 + 0 ∧
  sNow + 10 * (0 + 0) = qNow + 9 + 1 + 0

theorem nonzero_current_back_is_locally_possible :
    ∃ uBack uBackNext r rBackNext q : Nat,
      LocalPorts uBack uBackNext r rBackNext q ∧
      uBack ≠ 0 ∧ r ≠ 9 := by
  refine ⟨1,1,0,1,2,?_⟩
  decide

theorem following_reflected_bit_changes_both_outputs :
    LocalPorts 1 1 0 0 1 ∧ LocalPorts 1 1 0 1 2 ∧
    QToSPorts 0 1 11 ∧ QToSPorts 1 2 12 := by
  decide

#print axioms nonzero_current_back_is_locally_possible
#print axioms following_reflected_bit_changes_both_outputs
end P196.Research.Counterexamples.NineCorridorFreeBits
