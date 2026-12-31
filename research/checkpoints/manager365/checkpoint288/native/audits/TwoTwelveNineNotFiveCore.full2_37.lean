import P196.Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore

open Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore

set_option autoImplicit false
set_option Elab.async false

/- Full public proposition: 27 explicit inputs. -/
example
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
  exact Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore.low_two_high_return_restriction w4 v4 c4 a4 cw5 cv5 cc5 bw5 bv4 bv5 bc5 ba4 ba5 hW hBW5 hBV5 hBC5 hBA5 hBackW hCarryW hWV hCarryV hBackV hVC hCarryC hCA hBackA

/- Full public proposition: 10 explicit inputs. -/
example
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
  exact Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore.remaining_initial_six_nine_cases a3 ba4 b3 bb4 g3 e3 hA hBA4 hIncoming hRows

#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore.low_two_high_return_restriction
#print axioms Direct196Nongrowth.KFourTwoTwelveNineNotFiveCore.remaining_initial_six_nine_cases
