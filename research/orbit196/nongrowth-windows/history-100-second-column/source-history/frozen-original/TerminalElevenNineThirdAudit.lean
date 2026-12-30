import P196.Direct196Nongrowth.TerminalElevenNineThird

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.TerminalElevenNineThird

set_option autoImplicit false
set_option Elab.async false

#check (physical_terminal100_eleven_nine_third_exclusions :
  ∀ (g : Nat → Nat) (N : Nat),
    Admissible N g → 3 ≤ N → g 0 = 11 → g 1 = 9 →
    carry g N = 1 →
    carry (nextColumns g N) (N + 1) = 0 →
    carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0 →
    nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9 →
    g 2 ≠ 3 ∧ g 2 ≠ 8 ∧ g 2 ≠ 12 ∧ g 2 ≠ 17)

#print axioms physical_terminal100_eleven_nine_third_exclusions
