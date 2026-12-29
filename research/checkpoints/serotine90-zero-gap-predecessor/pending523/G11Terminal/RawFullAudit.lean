import P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hcG : carry g N = 1) (hG3 : g 3 = 11)
    (hZero : carry (nextColumns g N) (N - 3) = 0) : g 4 ≠ 8 :=
  growing_eleven_fifth_ne_eight g N hg hN hcG hG3 hZero

example
    (g d : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hG3 : g 3 = 11)
    (hMap : terminalFourthValues (g 3) (carry g (N - 4))
      (carry (nextColumns g N) (N - 3))
      (carry (nextColumns (nextColumns g N) (N + 1)) (N - 3)) = (d 2, d 3))
    (hD3 : d 3 ≤ 9) :
    (terminalFourthValues (g 3) (carry g (N - 4))
      (carry (nextColumns g N) (N - 3))
      (carry (nextColumns (nextColumns g N) (N + 1)) (N - 3)) = (d 2, d 3)) ∧
    ElevenTerminalPorts g d N :=
  physical_terminal_eleven_low_fifth g d N hg hN hcG hcE hG3 hMap hD3

example
    (g d : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hG3 : g 3 = 11)
    (hMap : terminalFourthValues (g 3) (carry g (N - 4))
      (carry (nextColumns g N) (N - 3))
      (carry (nextColumns (nextColumns g N) (N + 1)) (N - 3)) = (d 2, d 3))
    (hD3 : d 3 ≤ 9) :
    (terminalFourthValues (g 3) (carry g (N - 4))
      (carry (nextColumns g N) (N - 3))
      (carry (nextColumns (nextColumns g N) (N + 1)) (N - 3)) = (d 2, d 3)) ∧
    (d 2 = 0 ∧ carry (nextColumns g N) (N - 3) = 0 ∧
      d 3 = 8 + carry (nextColumns (nextColumns g N) (N + 1)) (N - 3) ∧ g 4 ≠ 8) :=
  physical_terminal_eleven_low_fifth g d N hg hN hcG hcE hG3 hMap hD3

#print axioms P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth.growing_eleven_fifth_ne_eight
#print axioms P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth.physical_terminal_eleven_low_fifth
