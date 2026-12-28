import P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example
    (g : Nat → Nat) (W : Nat)
    (hg : Admissible W g) (hRoom : 4 ≤ W)
    (hGrow : carry g W = 1)
    (hPrefix : g 0 = 11 ∧ g 1 = 2 ∧ g 2 = 7)
    (hHigh : 10 ≤ g 3) :
    nextColumns g W 0 = 2 ∧
    nextColumns g W 1 = 4 ∧
    nextColumns g W 2 = 9 ∧
    nextColumns g W 3 + 2 = g 3 := by
  exact P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix.growing_eleven_two_seven_high_prefix
    g W hg hRoom hGrow hPrefix hHigh

#print axioms P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix.growing_eleven_two_seven_high_prefix
