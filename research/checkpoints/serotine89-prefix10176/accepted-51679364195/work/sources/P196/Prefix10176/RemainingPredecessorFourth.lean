import P196.Prefix10176.GrowingPredecessorFourth

/-!
SOURCE_ONLY_UNCOMPILED. This separate module requires the original
GrowingPredecessorFourth gate to be accepted before any new native gate.
The currently frozen source and audit are not modified by this file.

Two complementary head branches use the same actual A -> B -> C history,
with widths L,L,L+1. Prefix classifications remain hypotheses. All carry
cuts are the recursively computed carries of their displayed physical
rows. No case is asserted realizable and no all-time exclusion is claimed.
-/

namespace P196.Prefix10176.RemainingPredecessorFourth

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem physical_6314_predecessor_fourth_cases
    (A B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hAp : A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14)
    (hBp : B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry A (L - 3) = 1 ∧
    ((A 3 = 13 ∧ B 3 = 7 ∧ C 3 = 16 ∧ carry A (L - 4) = 0) ∨
     (A 3 = 13 ∧ B 3 = 8 ∧ C 3 = 17 ∧ carry A (L - 4) = 1) ∨
     (A 3 = 14 ∧ B 3 = 9 ∧ C 3 = 18 ∧ carry A (L - 4) = 0)) := by
  have haB := physical_step_admissible A B L L haA hAB
  obtain ⟨_, _, hCeq, hBcases, _⟩ :=
    P196.Prefix10176.GrowingPredecessorFourth.physical_growth_fourth_cases
      B C L hL haB hBC hgB hBp hCp hC3
  rcases hAp with ⟨hA0, hA1, hA2⟩
  have hB2 : B 2 = 9 := hBp.2.2
  have hA3le := haA.2.2.1 3 (by omega)
  have hAback3le := carry_bounded A L haA.2.2.1 (L - 3) (by omega)
  have hAback4le := carry_bounded A L haA.2.2.1 (L - 4) (by omega)
  have hAlow2 : carry A 2 = 0 := by simp [carry, hA0, hA1]
  have hAlow3 : carry A 3 = 1 := by simp [carry, hA0, hA1, hA2]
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
    omega

theorem physical_689_predecessor_fourth_cases
    (A B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hAp : A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9)
    (hBp : B 0 = 12 ∧ B 1 = 16 ∧ B 2 = 18)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry A (L - 3) = 0 ∧ A 3 ≤ 9 ∧
    carry B (L - 2) = 1 ∧ carry B 3 = 1 ∧
    C 3 = (B 3 + 1) % 10 + (18 + carry B (L - 3)) % 10 ∧
    ((A 3 = 3 ∧ B 3 = 7 ∧ C 3 = 16 ∧
        carry A (L - 4) = 1 ∧ carry B (L - 3) = 0) ∨
     (A 3 = 4 ∧ B 3 = 8 ∧ C 3 = 17 ∧
        carry A (L - 4) = 0 ∧ carry B (L - 3) = 0) ∨
     (A 3 = 8 ∧ B 3 = 16 ∧ C 3 = 16 ∧
        carry A (L - 4) = 0 ∧ carry B (L - 3) = 1) ∨
     (A 3 = 8 ∧ B 3 = 17 ∧ C 3 = 17 ∧
        carry A (L - 4) = 1 ∧ carry B (L - 3) = 1) ∨
     (A 3 = 9 ∧ B 3 = 18 ∧ C 3 = 18 ∧
        carry A (L - 4) = 0 ∧ carry B (L - 3) = 1)) := by
  have haB := physical_step_admissible A B L L haA hAB
  rcases hAp with ⟨hA0, hA1, hA2⟩
  rcases hBp with ⟨hB0, hB1, hB2⟩
  rcases hCp with ⟨_hC0, _hC1, hC2⟩
  have hA3le := haA.2.2.1 3 (by omega)
  have hB3le := haB.2.2.1 3 (by omega)
  have hAback3le := carry_bounded A L haA.2.2.1 (L - 3) (by omega)
  have hAback4le := carry_bounded A L haA.2.2.1 (L - 4) (by omega)
  have hBback2le := carry_bounded B L haB.2.2.1 (L - 2) (by omega)
  have hBback3le := carry_bounded B L haB.2.2.1 (L - 3) (by omega)
  have hBback4le := carry_bounded B L haB.2.2.1 (L - 4) (by omega)
  have hAlow2 : carry A 2 = 0 := by simp [carry, hA0, hA1]
  have hAlow3 : carry A 3 = 0 := by simp [carry, hA0, hA1, hA2]
  have hBlow2 : carry B 2 = 1 := by simp [carry, hB0, hB1]
  have hBlow3 : carry B 3 = 1 := by simp [carry, hB0, hB1, hB2]
  have hi2 : L - 1 - 1 = L - 2 := by omega
  have hi3 : L - 1 - 2 = L - 3 := by omega
  have hi4 : L - 1 - 3 = L - 4 := by omega
  have hAback3 : carry A (L - 3) = 0 := by
    have he := physical_nongrowth A B L L 2 hAB haA hzA (by omega)
    rw [hi3, hB2, hA2, hAlow2] at he
    omega
  have htA3 := (local_facts A L 3 haA (by omega)).high_eq
  rw [hi4, hAback3] at htA3
  have hA3small : A 3 ≤ 9 := by omega
  have heA3 := physical_fourth_nongrowth A B L L hAB haA hzA (by omega)
  rw [hAlow3] at heA3
  have hAB3eq : B 3 = 2 * A 3 + carry A (L - 4) := by omega
  have hBback2 : carry B (L - 2) = 1 := by
    have he := physical_growth_shifted B C L (L + 1) 1 hBC haB hgB (by omega)
    rw [hi2, hC2, hB2, hB1, hBlow2] at he
    omega
  have hBC3 : C 3 = (B 3 + 1) % 10 +
      (18 + carry B (L - 3)) % 10 := by
    simpa only [hBlow3, hB2] using
      physical_fourth_growth B C L (L + 1) hBC haB hgB (by omega)
  have htB3 := (local_facts B L 3 haB (by omega)).high_eq
  rw [hi4] at htB3
  have hBcases :
      (B 3 = 7 ∧ C 3 = 16 ∧ carry B (L - 3) = 0) ∨
      (B 3 = 8 ∧ C 3 = 17 ∧ carry B (L - 3) = 0) ∨
      (B 3 = 16 ∧ C 3 = 16 ∧ carry B (L - 3) = 1) ∨
      (B 3 = 17 ∧ C 3 = 17 ∧ carry B (L - 3) = 1) ∨
      (B 3 = 18 ∧ C 3 = 18 ∧ carry B (L - 3) = 1) := by
    have hcut : carry B (L - 3) = 0 ∨ carry B (L - 3) = 1 := by omega
    rcases hcut with hcut0 | hcut1
    · have hsmall : B 3 = 7 ∨ B 3 = 8 := by omega
      rcases hsmall with hB7 | hB8
      · left
        omega
      · right
        left
        omega
    · have hlarge : B 3 = 16 ∨ B 3 = 17 ∨ B 3 = 18 := by omega
      rcases hlarge with hB16 | hB17 | hB18
      · right
        right
        left
        omega
      · right
        right
        right
        left
        omega
      · right
        right
        right
        right
        omega
  refine ⟨hAback3, hA3small, hBback2, hBlow3, hBC3, ?_⟩
  rcases hBcases with hB7 | hB8 | hB16 | hB17 | hB18
  · rcases hB7 with ⟨hB7eq, hC16, hcut0⟩
    left
    omega
  · rcases hB8 with ⟨hB8eq, hC17, hcut0⟩
    right
    left
    omega
  · rcases hB16 with ⟨hB16eq, hC16, hcut1⟩
    right
    right
    left
    omega
  · rcases hB17 with ⟨hB17eq, hC17, hcut1⟩
    right
    right
    right
    left
    omega
  · rcases hB18 with ⟨hB18eq, hC18, hcut1⟩
    right
    right
    right
    right
    omega

#print axioms physical_6314_predecessor_fourth_cases
#print axioms physical_689_predecessor_fourth_cases

end P196.Prefix10176.RemainingPredecessorFourth
