import P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness
import P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
An additional real ancestor is obtained by changing the canonical S
numeral while preserving its ENTIRE paired row and every future Q..P
numeral. No claim is made that the old literal S itself has a preimage.
The new pair-word prefix is [2,13,11,15,6,6,0].

Three real ancestors now precede U. The first local palindrome is at10,
with the same terminal low row at9. New modular phases107,108 and the
same width inequalities are supplied. Both new integers are excluded
from every actual196 time by the existing exact Q exclusion.
This does not exclude arbitrary local000 histories or resolve P196.
-/
namespace P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

abbrev dA : Nat → Nat := P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.digitsOf 14260600000000000000000000069991
abbrev qA : Nat → Nat := columnSum dA 32
abbrev dSAlt : Nat → Nat := P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.digitsOf 34256600000000000000000000676232
abbrev qSAlt : Nat → Nat := columnSum dSAlt 32

private theorem previous_phase (r : Nat) (hr : r < 9)
    (h : (2 * r) % 9 = 7) : r = 8 := by omega

private theorem previous_mod99 (r : Nat) (hr : r < 99)
    (h9 : r % 9 = 8) (h11 : r % 11 = 0) : r = 44 := by omega

theorem new_canonical_rows :
    Canonical 14260600000000000000000000069991 dA 32 ∧
    Canonical 34256600000000000000000000676232 dSAlt 32 := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 32, dA j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩
  · refine ⟨by decide, ?_, by decide, by decide⟩
    intro i hi
    have h : ∀ j : Fin 32, dSAlt j.val ≤ 9 := by decide
    exact h ⟨i, hi⟩

theorem new_numeric_steps :
    step 14260600000000000000000000069991 = 34256600000000000000000000676232 ∧
    step 34256600000000000000000000676232 = 57524200000000000000000001341475 := by
  decide

theorem same_entire_S_pair_word :
    ∀ i, i < 32 → qSAlt i = P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.qS i := by
  have h : ∀ j : Fin 32, qSAlt j.val = P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.qS j.val := by decide
  exact fun i hi => h ⟨i, hi⟩

theorem new_full_transition_maps :
    (∀ i, i < 32 → nextColumns qA 32 i = qSAlt i) ∧
    (∀ i, i < 32 → nextColumns qSAlt 32 i = P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.qQ i) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ j : Fin 32, nextColumns qA 32 j.val = qSAlt j.val := by decide
    exact fun i hi => h ⟨i, hi⟩
  · have h : ∀ j : Fin 32,
        nextColumns qSAlt 32 j.val = P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.qQ j.val := by decide
    exact fun i hi => h ⟨i, hi⟩

theorem new_folded_rows_and_carries :
    List.ofFn (fun i : Fin 32 => qA i.val) = [2, 13, 11, 15, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 15, 11, 13, 2] ∧
    List.ofFn (fun i : Fin 33 => carry qA i.val) = [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0] ∧
    List.ofFn (fun i : Fin 32 => qSAlt i.val) = [5, 7, 4, 11, 13, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 11, 4, 7, 5] ∧
    List.ofFn (fun i : Fin 33 => carry qSAlt i.val) = [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0] := by
  decide

theorem new_growth_and_ancestry_ports :
    carry qA 32 = 0 ∧ nextWidth qA 32 = 32 ∧
    carry qSAlt 32 = 0 ∧ nextWidth qSAlt 32 = 32 ∧
    qA 0 = 2 ∧ qA 1 = 13 ∧ qA 2 = 11 ∧ qA 3 = 15 ∧
    qA 4 = 6 ∧ qA 5 = 6 ∧ qA 6 = 0 ∧
    qSAlt 0 = 5 ∧ qSAlt 1 = 7 ∧ qSAlt 2 = 4 ∧
    carry qA 1 = 0 ∧ carry qA 2 = 1 ∧ carry qA 3 = 1 ∧
    carry qA 31 = 1 ∧ carry qA 30 = 1 ∧ carry qA 29 = 1 := by
  decide

theorem new_arithmetic_profile_107_108 :
    (14260600000000000000000000069991 % 9 = 8 ∧ 14260600000000000000000000069991 % 11 = 0 ∧
     14260600000000000000000000069991 % 99 = 44 ∧ 107 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 107 + 7) ∧
    (34256600000000000000000000676232 % 9 = 7 ∧ 34256600000000000000000000676232 % 11 = 0 ∧
     34256600000000000000000000676232 % 99 = 88 ∧ 108 + 11 ≤ 4 * 32 ∧ 2 * 32 ≤ 108 + 7) := by
  decide

theorem matching_new_phases_107_108 :
    14260600000000000000000000069991 % 9 = orbit 196 107 % 9 ∧
    14260600000000000000000000069991 % 99 = orbit 196 107 % 99 ∧
    34256600000000000000000000676232 % 9 = orbit 196 108 % 9 ∧
    34256600000000000000000000676232 % 99 = orbit 196 108 % 99 := by
  have h108 : orbit 196 108 % 9 = 7 :=
    P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.matching_mod9_ages108_117.1.symm.trans
      (by decide : 10024700000000000000000000599474 % 9 = 7)
  have hStep : orbit 196 108 % 9 = (2 * (orbit 196 107 % 9)) % 9 := by
    change step (orbit 196 107) % 9 = (2 * (orbit 196 107 % 9)) % 9
    simpa only [Nat.mul_mod, Nat.mod_mod] using step_mod9 (orbit 196 107)
  have h107 : orbit 196 107 % 9 = 8 :=
    previous_phase (orbit 196 107 % 9) (Nat.mod_lt _ (by decide))
      (hStep.symm.trans h108)
  have hNine : (orbit 196 107 % 99) % 9 = 8 :=
    (Nat.mod_mod_of_dvd (orbit 196 107) (by decide : 9 ∣ 99)).trans h107
  have hEleven : (orbit 196 107 % 99) % 11 = 0 :=
    (Nat.mod_mod_of_dvd (orbit 196 107) (by decide : 11 ∣ 99)).trans
      (AstraModular.orbit_mod11_eq_zero_of_six_le 196 107 (by decide) (by decide))
  have h10799 : orbit 196 107 % 99 = 44 :=
    previous_mod99 (orbit 196 107 % 99) (Nat.mod_lt _ (by decide)) hNine hEleven
  exact ⟨(by decide : 14260600000000000000000000069991 % 9 = 8).trans h107.symm,
    (by decide : 14260600000000000000000000069991 % 99 = 44).trans h10799.symm,
    (by decide : 34256600000000000000000000676232 % 9 = 10024700000000000000000000599474 % 9).trans
      P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.matching_mod9_ages108_117.1,
    (by decide : 34256600000000000000000000676232 % 99 = 10024700000000000000000000599474 % 99).trans
      P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.matching_mod99_ages108_117.1⟩

theorem same_entire_future_from_Q :
    ∀ k : Nat, orbit 14260600000000000000000000069991 (k + 2) =
      orbit 57524200000000000000000001341475 k := by
  intro k
  have hTwo : orbit 14260600000000000000000000069991 2 = 57524200000000000000000001341475 := by
    change step (step 14260600000000000000000000069991) = 57524200000000000000000001341475
    rw [new_numeric_steps.1, new_numeric_steps.2]
  rw [Nat.add_comm k 2, LychrelCertificates.orbit_add]
  exact congrArg (fun n => orbit n k) hTwo

theorem first_palindrome_at_ten :
    (∀ k, k ≤ 9 → ¬ Palindrome (orbit 14260600000000000000000000069991 k)) ∧
    Palindrome (orbit 14260600000000000000000000069991 10) := by
  constructor
  · intro k hk
    cases k with
    | zero => decide
    | succ j =>
      cases j with
      | zero =>
        change ¬ Palindrome (step 14260600000000000000000000069991)
        rw [new_numeric_steps.1]
        decide
      | succ j =>
        rw [same_entire_future_from_Q j]
        have hOld := P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.first_palindrome_at_nine.1
          (j + 1) (Nat.le_of_succ_le_succ hk)
        rw [← orbit_from_step 10024700000000000000000000599474 j,
          P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.numeric_steps.1] at hOld
        exact hOld
  · have hOld := P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.first_palindrome_at_nine.2.1
    rw [← orbit_from_step 10024700000000000000000000599474 8,
      P196.Direct196Nongrowth.Earlier000Terminal100LowPhysicalWitness.numeric_steps.1] at hOld
    have hNew : orbit 14260600000000000000000000069991 10 = orbit 57524200000000000000000001341475 8 :=
      same_entire_future_from_Q 8
    rw [hNew]
    exact hOld

theorem new_ancestors_outside_actual196 :
    ∀ k : Nat,
      14260600000000000000000000069991 ≠ orbit 196 k ∧
      34256600000000000000000000676232 ≠ orbit 196 k := by
  intro k
  have hQ1 := (P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation.all_ten_fixture_rows_outside_actual196 (k + 1)).2.1
  have hQ2 := (P196.Direct196Nongrowth.Earlier000Terminal100LowActualSeparation.all_ten_fixture_rows_outside_actual196 (k + 2)).2.1
  constructor
  · intro h
    have hTwo : orbit 14260600000000000000000000069991 2 = 57524200000000000000000001341475 :=
      same_entire_future_from_Q 0
    have hFuture := congrArg (fun n => orbit n 2) h
    rw [hTwo, ← LychrelCertificates.orbit_add] at hFuture
    exact hQ2 hFuture
  · intro h
    have hFuture := congrArg step h
    rw [new_numeric_steps.2] at hFuture
    change 57524200000000000000000001341475 = orbit 196 (k + 1) at hFuture
    exact hQ1 hFuture

#print axioms new_canonical_rows
#print axioms new_numeric_steps
#print axioms same_entire_S_pair_word
#print axioms new_full_transition_maps
#print axioms new_folded_rows_and_carries
#print axioms new_growth_and_ancestry_ports
#print axioms new_arithmetic_profile_107_108
#print axioms matching_new_phases_107_108
#print axioms same_entire_future_from_Q
#print axioms first_palindrome_at_ten
#print axioms new_ancestors_outside_actual196

end P196.Direct196Nongrowth.Earlier000Terminal100ThreeAncestorWitness
