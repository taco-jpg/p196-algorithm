import P196.Foundations.LychrelDigitSums

/-!
Exact scalar consequence of the SAME growing P -> W, nongrowing W -> V,
and growing V -> C index4 equations. The P4=9, betaP4=betaP5=1 case
is retained explicitly; its W4=9 output has the same contradiction.
No prefix search, actual-orbit witness, or native claim.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineNotFourCore

set_option autoImplicit false
set_option Elab.async false

def GrowingElevenLowCases
    (p3 p4 w4 cp4 cp5 bp3 bp4 bp5 : Nat) : Prop :=
  (p3 = 9 ∧ p4 = 0 ∧ w4 = 9 ∧ cp4 = 0 ∧ cp5 = 0 ∧
    bp3 = 0 ∧ bp4 = 0) ∨
  (p3 = 18 ∧ p4 = 0 ∧ w4 = 9 ∧ cp4 = 1 ∧ cp5 = 0 ∧
    bp3 = 1 ∧ bp4 = 0) ∨
  (p3 = 18 ∧ p4 = 9 ∧ w4 = 8 ∧ cp4 = 1 ∧ cp5 = 1 ∧
    bp3 = 1 ∧ bp4 = 0 ∧ bp5 = 0) ∨
  (p3 = 18 ∧ p4 = 9 ∧ w4 = 9 ∧ cp4 = 1 ∧ cp5 = 1 ∧
    bp3 = 1 ∧ bp4 = 1 ∧ bp5 = 1)

theorem growing_eleven_reflected_zero_cases
    (p3 p4 w4 cp4 cp5 bp3 bp4 bp5 bw5 : Nat)
    (hP4 : p4 ≤ 18) (hBP5 : bp5 ≤ 1) (hBW5 : bw5 ≤ 1)
    (hPorts :
      (p3 = 9 ∧ cp4 = 0 ∧ bp3 = 0 ∧ bp4 = 0) ∨
      (p3 = 18 ∧ cp4 = 1 ∧ bp3 = 1))
    (hCarry : cp5 = (p4 + cp4) / 10)
    (hBackP : bp4 = (p4 + bp5) / 10)
    (hBackW : (w4 + bw5) / 10 = 0)
    (hMap : w4 + 10 * (cp5 + bp3) = p4 + p3 + cp4 + bp4) :
    GrowingElevenLowCases p3 p4 w4 cp4 cp5 bp3 bp4 bp5 ∧
      (w4 = 8 ∨ w4 = 9) ∧ (w4 = 9 → bw5 = 0) := by
  have hW4 : w4 ≤ 9 := by omega
  have hCases : GrowingElevenLowCases p3 p4 w4 cp4 cp5 bp3 bp4 bp5 := by
    rcases hPorts with ⟨hP3, hCP4, hBP3, hBP4⟩ | ⟨hP3, hCP4, hBP3⟩
    · have hP0 : p4 = 0 := by omega
      have hCP5 : cp5 = 0 := by omega
      have hW9 : w4 = 9 := by omega
      exact Or.inl ⟨hP3, hP0, hW9, hCP4, hCP5, hBP3, hBP4⟩
    · by_cases hSmall : p4 < 9
      · have hP0 : p4 = 0 := by omega
        have hCP5 : cp5 = 0 := by omega
        have hBP4 : bp4 = 0 := by omega
        have hW9 : w4 = 9 := by omega
        exact Or.inr (Or.inl ⟨hP3, hP0, hW9, hCP4, hCP5, hBP3, hBP4⟩)
      · have hP9 : p4 = 9 := by
          by_cases hBelowTen : p4 < 10
          · omega
          · have hCP5 : cp5 = 1 := by omega
            have hBP4 : bp4 = 1 := by omega
            omega
        have hCP5 : cp5 = 1 := by omega
        by_cases hBP4 : bp4 = 0
        · have hBP5zero : bp5 = 0 := by omega
          have hW8 : w4 = 8 := by omega
          exact Or.inr (Or.inr (Or.inl
            ⟨hP3, hP9, hW8, hCP4, hCP5, hBP3, hBP4, hBP5zero⟩))
        · have hBP4one : bp4 = 1 := by omega
          have hBP5one : bp5 = 1 := by omega
          have hW9 : w4 = 9 := by omega
          exact Or.inr (Or.inr (Or.inr
            ⟨hP3, hP9, hW9, hCP4, hCP5, hBP3, hBP4one, hBP5one⟩))
  refine ⟨hCases, ?_, ?_⟩
  · rcases hCases with h | h | h | h <;> omega
  · intro hW9
    omega

theorem low_two_return_impossible
    (w4 v4 c4 cw5 cv5 bw5 bv4 bv5 bc5 : Nat)
    (hW : w4 = 8 ∨ w4 = 9)
    (hBW5 : bw5 ≤ 1) (hBV5 : bv5 ≤ 1)
    (hBackW : (w4 + bw5) / 10 = 0)
    (hCarryW : cw5 = (w4 + 1) / 10)
    (hWV : v4 + 10 * cw5 = 2 * w4 + 1 + bw5)
    (hCarryV : cv5 = v4 / 10)
    (hBackV : bv4 = (v4 + bv5) / 10)
    (hVC : c4 + 10 * cv5 = v4 + 2 + bv4)
    (hBackC : (c4 + bc5) / 10 = 0) : False := by
  have hC4 : c4 ≤ 9 := by omega
  rcases hW with hEight | hNine
  · have hV4 : v4 = 17 + bw5 := by omega
    have hBV4 : bv4 = 1 := by omega
    have hCV5 : cv5 = 1 := by omega
    have hC : c4 = 10 + bw5 := by omega
    omega
  · have hBW : bw5 = 0 := by omega
    have hV4 : v4 = 9 := by omega
    have hCV5 : cv5 = 0 := by omega
    have hC : c4 = 11 + bv4 := by omega
    omega

#print axioms GrowingElevenLowCases
#print axioms growing_eleven_reflected_zero_cases
#print axioms low_two_return_impossible

end Direct196Nongrowth.KFourTwoTwelveNineNotFourCore
