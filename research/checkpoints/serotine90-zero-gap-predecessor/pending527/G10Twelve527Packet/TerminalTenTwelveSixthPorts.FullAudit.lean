import P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (y z b d : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 8 + y)
    (hD : d = b % 10 + (b + z) % 10) (hLow : d ≤ 9) :
    y = 1 ∧ z = 1 ∧ b = 9 := by
  exact four_low_terminal_carries y z b d hy hz hB hD hLow

example
    (a x A e z b w : Nat)
    (ha : a ≤ 18) (hx : x ≤ 1) (hA : A ≤ 1)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hBackA : A = (a + x) / 10)
    (hE : e = (a + 1) % 10 + (2 + A))
    (hBackE : 1 = (e + z) / 10)
    (hB : b = e % 10 + (e + z) % 10)
    (hBackB : 1 = (b + w) / 10) :
    e = 9 ∧ z = 1 ∧ (a = 6 ∨ a = 15) := by
  exact ten_twelve_sixth_terminal_ports a x A e z b w ha hx hA hz hw hBackA hE hBackE hB hBackB

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 12)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    let e := nextColumns g N
    let b := nextColumns e (N + 1)
    carry g (N - 4) = 1 ∧ carry g 5 = 1 ∧
    e 4 = 4 ∧ carry e 4 = 0 ∧ carry b 4 = 0 ∧
    carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1 ∧
    e 5 = 9 ∧ carry e ((N + 1) - 6) = 1 ∧
    (g 5 = 6 ∨ g 5 = 15) := by
  exact physical_ten_twelve_sixth_terminal_ports g N hg hN hG2 hG3 hG4 hcG hcE hcB hD4

#print axioms P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts.four_low_terminal_carries
#print axioms P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts.ten_twelve_sixth_terminal_ports
#print axioms P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts.physical_ten_twelve_sixth_terminal_ports
