import P196.Foundations.LychrelDigitSums

/-!
SAME W -> V -> C -> A index4 equations in the initial A3=5 branch.
Both W4=8/9 outcomes are retained. The result fixes betaA4=0.
No actual caller premise is added by this scalar theorem; the attachment
must supply every displayed equation from the existing rows.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore

set_option autoImplicit false
set_option Elab.async false

theorem low_two_high_return_restriction
    (w4 v4 c4 a4 cw5 cv5 cc5 bw5 bv4 bv5 bc5 ba4 ba5 : Nat)
    (hW : w4 = 8 ∨ w4 = 9)
    (hBW5 : bw5 ≤ 1) (hBV5 : bv5 ≤ 1) (hBC5 : bc5 ≤ 1) (hBA5 : ba5 ≤ 1)
    (hBackW : (w4 + bw5) / 10 = 0)
    (hCarryW : cw5 = (w4 + 1) / 10)
    (hWV : v4 + 10 * cw5 = 2 * w4 + 1 + bw5)
    (hCarryV : cv5 = v4 / 10)
    (hBackV : bv4 = (v4 + bv5) / 10)
    (hVC : c4 + 10 * cv5 = v4 + 2 + bv4)
    (hCarryC : cc5 = (c4 + 1) / 10)
    (hCA : a4 + 10 * (cc5 + 1) = 2 * c4 + 1 + bc5)
    (hBackA : ba4 = (a4 + ba5) / 10) :
    10 ≤ c4 ∧ c4 ≤ 12 ∧ 1 ≤ a4 ∧ a4 ≤ 6 ∧ ba4 = 0 ∧
      ((w4 = 8 ∧ v4 = 17 + bw5 ∧ bv4 = 1 ∧ cv5 = 1 ∧
          c4 = 10 + bw5 ∧ cc5 = 1 ∧ a4 = 1 + 2 * bw5 + bc5) ∨
       (w4 = 9 ∧ bw5 = 0 ∧ v4 = 9 ∧ bv4 = bv5 ∧ cv5 = 0 ∧
          c4 = 11 + bv4 ∧ cc5 = 1 ∧ a4 = 3 + 2 * bv4 + bc5)) := by
  rcases hW with hEight | hNine
  · have hV4 : v4 = 17 + bw5 := by omega
    have hBV4 : bv4 = 1 := by omega
    have hCV5 : cv5 = 1 := by omega
    have hC4 : c4 = 10 + bw5 := by omega
    have hCC5 : cc5 = 1 := by omega
    have hA4 : a4 = 1 + 2 * bw5 + bc5 := by omega
    have hBA4 : ba4 = 0 := by omega
    exact ⟨by omega, by omega, by omega, by omega, hBA4,
      Or.inl ⟨hEight, hV4, hBV4, hCV5, hC4, hCC5, hA4⟩⟩
  · have hBW : bw5 = 0 := by omega
    have hV4 : v4 = 9 := by omega
    have hBV : bv4 = bv5 := by omega
    have hCV5 : cv5 = 0 := by omega
    have hC4 : c4 = 11 + bv4 := by omega
    have hCC5 : cc5 = 1 := by omega
    have hA4 : a4 = 3 + 2 * bv4 + bc5 := by omega
    have hBA4 : ba4 = 0 := by omega
    exact ⟨by omega, by omega, by omega, by omega, hBA4,
      Or.inr ⟨hNine, hBW, hV4, hBV, hCV5, hC4, hCC5, hA4⟩⟩

theorem remaining_initial_six_nine_cases
    (a3 ba4 b3 bb4 g3 e3 : Nat)
    (hA : a3 = 6 ∨ a3 = 9)
    (hBA4 : ba4 ≤ 1)
    (hIncoming :
      (a3 ≤ 8 ∧ b3 = 2 * a3 + 1 + ba4) ∨
      (a3 = 9 ∧ ba4 = 0 ∧ b3 = 9))
    (hRows :
      (b3 = 9 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9) ∨
      (b3 = 12 ∧ bb4 = 0 ∧ g3 = 4 ∧ e3 = 14) ∨
      (b3 = 13 ∧ bb4 = 1 ∧ g3 = 7 ∧ e3 = 17) ∨
      (b3 = 14 ∧ bb4 = 0 ∧ g3 = 8 ∧ e3 = 18) ∨
      (b3 = 14 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9)) :
    b3 ≠ 12 ∧ e3 ≠ 14 ∧
      ((a3 = 9 ∧ ba4 = 0 ∧ b3 = 9 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9) ∨
       (a3 = 6 ∧ ba4 = 0 ∧ b3 = 13 ∧ bb4 = 1 ∧ g3 = 7 ∧ e3 = 17) ∨
       (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14 ∧ bb4 = 0 ∧ g3 = 8 ∧ e3 = 18) ∨
       (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14 ∧ bb4 = 1 ∧ g3 = 9 ∧ e3 = 9)) := by
  have hJoin :
      (a3 = 9 ∧ ba4 = 0 ∧ b3 = 9) ∨
      (a3 = 6 ∧ ba4 = 0 ∧ b3 = 13) ∨
      (a3 = 6 ∧ ba4 = 1 ∧ b3 = 14) := by
    rcases hA with hSix | hNine
    · rcases hIncoming with ⟨hLow, hEq⟩ | ⟨hHigh, hBack, hEq⟩
      · have hBit : ba4 = 0 ∨ ba4 = 1 := by omega
        rcases hBit with hZero | hOne
        · exact Or.inr (Or.inl ⟨hSix, hZero, by omega⟩)
        · exact Or.inr (Or.inr ⟨hSix, hOne, by omega⟩)
      · omega
    · rcases hIncoming with ⟨hLow, hEq⟩ | ⟨hHigh, hBack, hEq⟩
      · omega
      · exact Or.inl ⟨hNine, hBack, hEq⟩
  rcases hRows with
    ⟨hB9, hBB, hG, hE⟩ | ⟨hB12, hBB, hG, hE⟩ |
    ⟨hB13, hBB, hG, hE⟩ | ⟨hB14, hBB, hG, hE⟩ |
    ⟨hB14, hBB, hG, hE⟩
  · have hA9 : a3 = 9 := by omega
    have hBack : ba4 = 0 := by omega
    exact ⟨by omega, by omega, Or.inl ⟨hA9, hBack, hB9, hBB, hG, hE⟩⟩
  · omega
  · have hA6 : a3 = 6 := by omega
    have hBack : ba4 = 0 := by omega
    exact ⟨by omega, by omega,
      Or.inr (Or.inl ⟨hA6, hBack, hB13, hBB, hG, hE⟩)⟩
  · have hA6 : a3 = 6 := by omega
    have hBack : ba4 = 1 := by omega
    exact ⟨by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨hA6, hBack, hB14, hBB, hG, hE⟩))⟩
  · have hA6 : a3 = 6 := by omega
    have hBack : ba4 = 1 := by omega
    exact ⟨by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨hA6, hBack, hB14, hBB, hG, hE⟩))⟩

#print axioms low_two_high_return_restriction
#print axioms remaining_initial_six_nine_cases

end Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore
