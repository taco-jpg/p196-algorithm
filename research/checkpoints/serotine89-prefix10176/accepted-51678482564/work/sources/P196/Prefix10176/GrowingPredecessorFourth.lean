import P196.Prefix10171.Branch1279.PhysicalTransport

/-!
SOURCE_ONLY_UNCOMPILED. Both endpoints require a separate strict compile,
same-object replay, and complete imported expected-type audit.
Necessary conditions on one finite physical history, with every carry
attached to its original row. No realization or all-time exclusion claim.
Existing head classifications are hypotheses and are not reproved here.
-/

namespace P196.Prefix10176.GrowingPredecessorFourth

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem physical_growth_fourth_cases
    (B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haB : Admissible L B)
    (hBC : PhysicalStep B C L (L + 1))
    (hgB : carry B L = 1)
    (hBp : B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry B (L - 2) = 0 ∧
    carry B (L - 3) = 0 ∧
    C 3 = B 3 + 9 ∧
    (B 3 = 7 ∨ B 3 = 8 ∨ B 3 = 9) ∧
    (B 3 = 9 → carry B (L - 4) = 0) := by
  rcases hBp with ⟨hB0, hB1, hB2⟩
  rcases hCp with ⟨_hC0, _hC1, hC2⟩
  have hB3le := haB.2.2.1 3 (by omega)
  have hBback2le := carry_bounded B L haB.2.2.1 (L - 2) (by omega)
  have hBback3le := carry_bounded B L haB.2.2.1 (L - 3) (by omega)
  have hBback4le := carry_bounded B L haB.2.2.1 (L - 4) (by omega)
  have hBlow2 : carry B 2 = 0 := by simp [carry, hB0, hB1]
  have hBlow3 : carry B 3 = 0 := by simp [carry, hB0, hB1, hB2]
  have hi2 : L - 1 - 1 = L - 2 := by omega
  have hi4 : L - 1 - 3 = L - 4 := by omega
  have hBback2 : carry B (L - 2) = 0 := by
    have he := physical_growth_shifted B C L (L + 1) 1 hBC haB hgB (by omega)
    rw [hi2, hC2, hB2, hB1, hBlow2] at he
    omega
  have heB3 := physical_fourth_growth B C L (L + 1) hBC haB hgB (by omega)
  rw [hBlow3, hB2] at heB3
  have hBback3 : carry B (L - 3) = 0 := by omega
  have htB3 := (local_facts B L 3 haB (by omega)).high_eq
  rw [hi4, hBback3] at htB3
  have hB3small : B 3 ≤ 9 := by omega
  have hCeq : C 3 = B 3 + 9 := by omega
  have hBcases : B 3 = 7 ∨ B 3 = 8 ∨ B 3 = 9 := by omega
  refine ⟨hBback2, hBback3, hCeq, hBcases, ?_⟩
  intro hB9
  omega

theorem physical_nongrowth_growth_fourth_cases
    (A B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hAp : A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9)
    (hBp : B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry A (L - 3) = 1 ∧
    ((A 3 = 13 ∧ B 3 = 7 ∧ C 3 = 16 ∧ carry A (L - 4) = 1) ∨
     (A 3 = 14 ∧ B 3 = 8 ∧ C 3 = 17 ∧ carry A (L - 4) = 0) ∨
     (A 3 = 9 ∧ B 3 = 9 ∧ C 3 = 18 ∧ carry A (L - 4) = 1) ∨
     (A 3 = 14 ∧ B 3 = 9 ∧ C 3 = 18 ∧ carry A (L - 4) = 1)) := by
  have haB := physical_step_admissible A B L L haA hAB
  obtain ⟨_, _, hCeq, hBcases, _⟩ :=
    physical_growth_fourth_cases B C L hL haB hBC hgB hBp hCp hC3
  rcases hAp with ⟨hA0, hA1, hA2⟩
  have hB2 : B 2 = 9 := hBp.2.2
  have hA3le := haA.2.2.1 3 (by omega)
  have hAback3le := carry_bounded A L haA.2.2.1 (L - 3) (by omega)
  have hAback4le := carry_bounded A L haA.2.2.1 (L - 4) (by omega)
  have hAlow2 : carry A 2 = 0 := by simp [carry, hA0, hA1]
  have hAlow3 : carry A 3 = 0 := by simp [carry, hA0, hA1, hA2]
  have hi3 : L - 1 - 2 = L - 3 := by omega
  have hi4 : L - 1 - 3 = L - 4 := by omega
  have hAback3 : carry A (L - 3) = 1 := by
    have he := physical_nongrowth A B L L 2 hAB haA hzA (by omega)
    rw [hi3, hB2, hA2, hAlow2] at he
    omega
  have heA3 := physical_fourth_nongrowth A B L L hAB haA hzA (by omega)
  rw [hAlow3] at heA3
  have htA3 := (local_facts A L 3 haA (by omega)).high_eq
  rw [hi4, hAback3] at htA3
  refine ⟨hAback3, ?_⟩
  rcases hBcases with hB7 | hB8 | hB9
  · left
    omega
  · right
    left
    omega
  · right
    right
    by_cases hA9 : A 3 = 9
    · left
      omega
    · right
      omega

#print axioms physical_growth_fourth_cases
#print axioms physical_nongrowth_growth_fourth_cases

end P196.Prefix10176.GrowingPredecessorFourth
