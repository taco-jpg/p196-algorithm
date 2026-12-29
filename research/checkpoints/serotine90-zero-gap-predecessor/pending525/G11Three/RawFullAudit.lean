import P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth
open P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete 9-input imported contract. -/
example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hF : TenElevenFifthResult u L 11 3)
    (hLower : u 4 = 12 → 8 ≤ u 5) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 11 3 ∧ u 4 = 12 ∧
    u 5 = 9 ∧ v 5 = 9 ∧ r 5 = 9 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧
    carry r (L - 6) = 0 ∧ nextColumns r L 5 = 9 := by
  exact physical_eleven_three_sixth u L hu hL hcU hcV hcR hF hLower

/-- Complete 15-input imported contract. -/
example
    (g d : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : ElevenGlobalFifthResult g d N)
    (hG4 : g 4 = 3) (hG5 : g 5 = 9)
    (hMap5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 = d 5)
    (hMap6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 = d 6)
    (hD5 : d 5 ≤ 9) (hD6 : d 6 ≤ 9) : False := by
  exact terminal_eleven_three_sixth_impossible g d N hg hN hcG hcE hcB hOld hG4 hG5 hMap5 hMap6 hD5 hD6

#print axioms P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction.physical_eleven_three_sixth
#print axioms P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction.terminal_eleven_three_sixth_impossible
