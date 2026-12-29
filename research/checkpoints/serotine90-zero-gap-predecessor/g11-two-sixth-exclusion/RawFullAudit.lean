import P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth
open P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete 11-input imported contract. -/
example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hK : 6 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 12) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧ 8 ≤ u 5 := by
  exact twelve_output_sixth_lower s q u J K L hq hK hHistory hPorts hU4

/-- Complete 9-input imported contract. -/
example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hF : TenElevenFifthResult u L 11 2)
    (hLower : u 4 = 12 → 8 ≤ u 5) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 11 2 ∧ u 4 = 12 ∧
    u 5 = 9 ∧ v 5 = 9 ∧ r 5 = 18 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 0 ∧
    nextColumns r L 5 = 17 + carry r (L - 6) ∧
    (17 ≤ nextColumns r L 5 ∧ nextColumns r L 5 ≤ 18) := by
  exact physical_eleven_two_sixth u L hu hL hcU hcV hcR hF hLower

/-- Complete 10-input imported contract. -/
example
    (g d : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hOld : ElevenGlobalFifthResult g d N)
    (hG4 : g 4 = 2) (hG5 : 17 ≤ g 5 ∧ g 5 ≤ 18) : False := by
  exact terminal_eleven_two_sixth_impossible g d N hg hN hcG hcE hOld hG4 hG5

#print axioms P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction.twelve_output_sixth_lower
#print axioms P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction.physical_eleven_two_sixth
#print axioms P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction.terminal_eleven_two_sixth_impossible
