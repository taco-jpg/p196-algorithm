import P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhProfiles
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g e b x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hG18 : g ≤ 18)
    (hGReverse : 1 = (g + x) / 10)
    (hBReverse : 1 = (b + z) / 10)
    (hGE : e = g % 10)
    (hEB : b = (e + 1) % 10 + (e + y) % 10) :
    g = 9 ∨ (14 ≤ g ∧ g ≤ 18) := by
  exact terminal_seventh_range g e b x y z hx hy hz hG18 hGReverse hBReverse hGE hEB

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hPorts : NineFourSixthPorts g N) :
    NineFourSixthPorts g N ∧ (g 6 = 9 ∨ (14 ≤ g 6 ∧ g 6 ≤ 18)) := by
  exact physical_terminal_nine_four_seventh_range g N hg hN hcG hcE hPorts

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hPorts : (let e := nextColumns (g) (N)
  let b := nextColumns e ((N) + 1)
  (g) 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry (g) 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry (g) 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry (g) ((N) - 4) = 0 ∧
  carry e ((N) - 3) = 1 ∧ carry b ((N) - 3) = 1 ∧
  carry e ((N) - 4) = 1 ∧ carry b ((N) - 4) = 1 ∧
  carry (g) ((N) - 5) = 1 ∧ carry (g) ((N) - 6) = 1 ∧
  carry e ((N) - 5) = 0 ∧ carry b ((N) - 5) = 1)) :
    (let e := nextColumns (g) (N)
  let b := nextColumns e ((N) + 1)
  (g) 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry (g) 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry (g) 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry (g) ((N) - 4) = 0 ∧
  carry e ((N) - 3) = 1 ∧ carry b ((N) - 3) = 1 ∧
  carry e ((N) - 4) = 1 ∧ carry b ((N) - 4) = 1 ∧
  carry (g) ((N) - 5) = 1 ∧ carry (g) ((N) - 6) = 1 ∧
  carry e ((N) - 5) = 0 ∧ carry b ((N) - 5) = 1) ∧ (g 6 = 9 ∨ (14 ≤ g 6 ∧ g 6 ≤ 18)) := by
  exact physical_terminal_nine_four_seventh_range g N hg hN hcG hcE hPorts

example
    (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10)
    (hChoices : a = 5 ∨ a = 6 ∨ a = 7)
    (hRange : g = 9 ∨ (14 ≤ g ∧ g ≤ 18)) :
    NineThirteenSeventhCases a b c g x y z := by
  exact flat_seventh_matched_profiles a b c g x y z hx hy hz hCReverse hAB hBC hCG hChoices hRange

example
    (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10)
    (hChoices : a = 5 ∨ a = 6 ∨ a = 7)
    (hRange : g = 9 ∨ (14 ≤ g ∧ g ≤ 18)) :
    (((a) = 5 ∧ (b) = 11 ∧ (c) = 4 ∧ (g) = 9 ∧ (x) = 1 ∧ (y) = 1 ∧ (z) = 0) ∨
  ((a) = 6 ∧ (b) = 12 ∧ (c) = 6 ∧ (g) = 14 ∧ (x) = 0 ∧ (y) = 1 ∧ (z) = 1) ∨
  ((a) = 6 ∧ (b) = 13 ∧ (c) = 7 ∧ (g) = 15 + (z) ∧ (x) = 1 ∧ (y) = 0 ∧ (z) ≤ 1) ∨
  ((a) = 6 ∧ (b) = 13 ∧ (c) = 8 ∧ (g) = 17 + (z) ∧ (x) = 1 ∧ (y) = 1 ∧ (z) ≤ 1) ∨
  ((a) = 7 ∧ (b) = 14 ∧ (c) = 9 ∧ (g) = 9 ∧ (x) = 0 ∧ (y) = 0 ∧ (z) = 0)) := by
  exact flat_seventh_matched_profiles a b c g x y z hx hy hz hCReverse hAB hBC hCG hChoices hRange

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hOld : NineThirteenFourUpstream u L)
    (hRange : nextColumns (nextColumns (nextColumns u L) L) L 6 = 9 ∨
      (14 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6 ∧
       nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 18)) :
    (NineThirteenFourUpstream u L ∧ (u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7)) ∧
    NineThirteenSeventhCases (u 6) (nextColumns u L 6)
      (nextColumns (nextColumns u L) L 6)
      (nextColumns (nextColumns (nextColumns u L) L) L 6)
      (carry u (L - 7)) (carry (nextColumns u L) (L - 7))
      (carry (nextColumns (nextColumns u L) L) (L - 7)) := by
  exact physical_nine_thirteen_four_seventh_profiles u L hu hL hcU hcV hcR hOld hRange

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hOld : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  (u) 4 = 7 ∧ (u) 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry (u) 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry (u) ((L) - 5) = 0 ∧ carry v ((L) - 5) = 1 ∧ carry r ((L) - 5) = 1 ∧
  carry (u) 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry (u) ((L) - 6) = 0 ∧ carry v ((L) - 6) = 1 ∧ carry r ((L) - 6) = 0))
    (hRange : nextColumns (nextColumns (nextColumns u L) L) L 6 = 9 ∨
      (14 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6 ∧
       nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 18)) :
    ((let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  (u) 4 = 7 ∧ (u) 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry (u) 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry (u) ((L) - 5) = 0 ∧ carry v ((L) - 5) = 1 ∧ carry r ((L) - 5) = 1 ∧
  carry (u) 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry (u) ((L) - 6) = 0 ∧ carry v ((L) - 6) = 1 ∧ carry r ((L) - 6) = 0) ∧ (u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7)) ∧
    (((u 6) = 5 ∧ (nextColumns u L 6) = 11 ∧ (nextColumns (nextColumns u L) L 6) = 4 ∧ (nextColumns (nextColumns (nextColumns u L) L) L 6) = 9 ∧ (carry u (L - 7)) = 1 ∧ (carry (nextColumns u L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 7)) = 0) ∨
  ((u 6) = 6 ∧ (nextColumns u L 6) = 12 ∧ (nextColumns (nextColumns u L) L 6) = 6 ∧ (nextColumns (nextColumns (nextColumns u L) L) L 6) = 14 ∧ (carry u (L - 7)) = 0 ∧ (carry (nextColumns u L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 7)) = 1) ∨
  ((u 6) = 6 ∧ (nextColumns u L 6) = 13 ∧ (nextColumns (nextColumns u L) L 6) = 7 ∧ (nextColumns (nextColumns (nextColumns u L) L) L 6) = 15 + (carry (nextColumns (nextColumns u L) L) (L - 7)) ∧ (carry u (L - 7)) = 1 ∧ (carry (nextColumns u L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns u L) L) (L - 7)) ≤ 1) ∨
  ((u 6) = 6 ∧ (nextColumns u L 6) = 13 ∧ (nextColumns (nextColumns u L) L 6) = 8 ∧ (nextColumns (nextColumns (nextColumns u L) L) L 6) = 17 + (carry (nextColumns (nextColumns u L) L) (L - 7)) ∧ (carry u (L - 7)) = 1 ∧ (carry (nextColumns u L) (L - 7)) = 1 ∧ (carry (nextColumns (nextColumns u L) L) (L - 7)) ≤ 1) ∨
  ((u 6) = 7 ∧ (nextColumns u L 6) = 14 ∧ (nextColumns (nextColumns u L) L 6) = 9 ∧ (nextColumns (nextColumns (nextColumns u L) L) L 6) = 9 ∧ (carry u (L - 7)) = 0 ∧ (carry (nextColumns u L) (L - 7)) = 0 ∧ (carry (nextColumns (nextColumns u L) L) (L - 7)) = 0)) := by
  exact physical_nine_thirteen_four_seventh_profiles u L hu hL hcU hcV hcR hOld hRange

#print axioms terminal_seventh_range
#print axioms physical_terminal_nine_four_seventh_range
#print axioms flat_seventh_matched_profiles
#print axioms physical_nine_thirteen_four_seventh_profiles
