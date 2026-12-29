import P196.Direct196Nongrowth.TerminalTenOneSixSeventh
open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hG5 : g 5 = 6) (hGL5 : carry g 5 = 0)
    (hE5 : nextColumns g N 5 = 7)
    (hEL5 : carry (nextColumns g N) 5 = 0)
    (hBL5 : carry (nextColumns (nextColumns g N) (N + 1)) 5 = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry e ((N + 1) - 6) = 0 ∧
    ((g 6 = 0 ∧ e 6 = 6 ∧ b 6 = 12 + carry e ((N + 1) - 7) ∧
      d 6 = 5 + 2 * carry e ((N + 1) - 7) + carry b ((N + 1) - 7)) ∨
     ((g 6 = 1 ∨ g 6 = 10) ∧ e 6 = 7 ∧
      carry e ((N + 1) - 7) = 0 ∧ carry b ((N + 1) - 7) = 0 ∧
      b 6 = 14 ∧ d 6 = 9)) := by
  exact P196.Direct196Nongrowth.TerminalTenOneSixSeventh.physical_six_terminal_next
    g N hg hN hcG hcE hcB hG5 hGL5 hE5 hEL5 hBL5 hD5 hD6

#print axioms P196.Direct196Nongrowth.TerminalTenOneSixSeventh.physical_six_terminal_next
