import P196.Direct196Nongrowth.TerminalNineFourSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalNineGlobalFifth
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Entire named full13 contract. -/
example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9)
    (hg3 : g 3 = 9) (hg4 : g 4 = 4)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    (TerminalFourthMap g N ∧ NineOrdinaryFourth g N) ∧
    6 ≤ N ∧ NineFourSixthPorts g N := by
  exact physical_terminal_nine_four_sixth_ports g N hg hN hg0 hg1 hg2 hg3 hg4 hcG hcE hcB hD2

/-- Entire expanded full13 contract, including every correlated carry. -/
example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9)
    (hg3 : g 3 = 9) (hg4 : g 4 = 4)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    (((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
    let b := nextColumns e (N + 1)
    let d := nextColumns b (N + 1)
    carry g (N - 3) = (g 3 + carry g (N - 4)) / 10 ∧
    terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (d 2, d 3)) g N) ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry e 4 = 0 ∧ carry b 4 = 0) g N)) ∧
    6 ≤ N ∧ ((fun (g : Nat → Nat) (N : Nat) =>
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  g 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry g 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry g 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry g (N - 4) = 0 ∧
  carry e (N - 3) = 1 ∧ carry b (N - 3) = 1 ∧
  carry e (N - 4) = 1 ∧ carry b (N - 4) = 1 ∧
  carry g (N - 5) = 1 ∧ carry g (N - 6) = 1 ∧
  carry e (N - 5) = 0 ∧ carry b (N - 5) = 1) g N) := by
  exact physical_terminal_nine_four_sixth_ports g N hg hN hg0 hg1 hg2 hg3 hg4 hcG hcE hcB hD2

#print axioms P196.Direct196Nongrowth.TerminalNineFourSixthPorts.physical_terminal_nine_four_sixth_ports
