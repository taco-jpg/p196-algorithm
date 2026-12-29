import P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles
open P196.Direct196Nongrowth.TerminalNineFourSeventhGlobal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (e b d y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = 7 ∨ e = 8)
    (hEB : b = (e + 1) % 10 + (e + y) % 10)
    (hBD : d = b % 10 + (b + z) % 10) :
    10 ≤ d := by
  exact two_flat_one_zero_seven_eight_high e b d y z hy hz hE hEB hBD

example
    (a b c g x y z : Nat)
    (hOld : NineThirteenSeventhCases a b c g x y z)
    (hNot17 : g ≠ 17) (hNot18 : g ≠ 18) :
    (g = 9 ∨ (14 ≤ g ∧ g ≤ 16)) ∧
    NineThirteenSeventhLowCases a b c g x y z := by
  exact seventh_profiles_low_cut a b c g x y z hOld hNot17 hNot18

example
    (a b c g x y z : Nat)
    (hOld : (((a) = 5 ∧ (b) = 11 ∧ (c) = 4 ∧ (g) = 9 ∧ (x) = 1 ∧ (y) = 1 ∧ (z) = 0) ∨
  ((a) = 6 ∧ (b) = 12 ∧ (c) = 6 ∧ (g) = 14 ∧ (x) = 0 ∧ (y) = 1 ∧ (z) = 1) ∨
  ((a) = 6 ∧ (b) = 13 ∧ (c) = 7 ∧ (g) = 15 + (z) ∧ (x) = 1 ∧ (y) = 0 ∧ (z) ≤ 1) ∨
  ((a) = 6 ∧ (b) = 13 ∧ (c) = 8 ∧ (g) = 17 + (z) ∧ (x) = 1 ∧ (y) = 1 ∧ (z) ≤ 1) ∨
  ((a) = 7 ∧ (b) = 14 ∧ (c) = 9 ∧ (g) = 9 ∧ (x) = 0 ∧ (y) = 0 ∧ (z) = 0)))
    (hNot17 : g ≠ 17) (hNot18 : g ≠ 18) :
    (g = 9 ∨ (14 ≤ g ∧ g ≤ 16)) ∧
    (((a) = 5 ∧ (b) = 11 ∧ (c) = 4 ∧ (g) = 9 ∧ (x) = 1 ∧ (y) = 1 ∧ (z) = 0) ∨
  ((a) = 6 ∧ (b) = 12 ∧ (c) = 6 ∧ (g) = 14 ∧ (x) = 0 ∧ (y) = 1 ∧ (z) = 1) ∨
  ((a) = 6 ∧ (b) = 13 ∧ (c) = 7 ∧ (g) = 15 + (z) ∧ (x) = 1 ∧ (y) = 0 ∧ (z) ≤ 1) ∨
  ((a) = 7 ∧ (b) = 14 ∧ (c) = 9 ∧ (g) = 9 ∧ (x) = 0 ∧ (y) = 0 ∧ (z) = 0)) := by
  exact seventh_profiles_low_cut a b c g x y z hOld hNot17 hNot18

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hPorts : NineFourSixthPorts g N)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    NineFourSixthPorts g N ∧ g 6 ≠ 17 ∧ g 6 ≠ 18 := by
  exact physical_terminal_nine_four_seventh_high_excluded g N hg hN hcG hcE hcB hPorts hD6

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hPorts : (let e := nextColumns (g) (N)
  let b := nextColumns e ((N) + 1)
  (g) 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry (g) 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry (g) 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry (g) ((N) - 4) = 0 ∧
  carry e ((N) - 3) = 1 ∧ carry b ((N) - 3) = 1 ∧
  carry e ((N) - 4) = 1 ∧ carry b ((N) - 4) = 1 ∧
  carry (g) ((N) - 5) = 1 ∧ carry (g) ((N) - 6) = 1 ∧
  carry e ((N) - 5) = 0 ∧ carry b ((N) - 5) = 1))
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    (let e := nextColumns (g) (N)
  let b := nextColumns e ((N) + 1)
  (g) 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry (g) 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry (g) 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry (g) ((N) - 4) = 0 ∧
  carry e ((N) - 3) = 1 ∧ carry b ((N) - 3) = 1 ∧
  carry e ((N) - 4) = 1 ∧ carry b ((N) - 4) = 1 ∧
  carry (g) ((N) - 5) = 1 ∧ carry (g) ((N) - 6) = 1 ∧
  carry e ((N) - 5) = 0 ∧ carry b ((N) - 5) = 1) ∧ g 6 ≠ 17 ∧ g 6 ≠ 18 := by
  exact physical_terminal_nine_four_seventh_high_excluded g N hg hN hcG hcE hcB hPorts hD6

#print axioms two_flat_one_zero_seven_eight_high
#print axioms seventh_profiles_low_cut
#print axioms physical_terminal_nine_four_seventh_high_excluded
