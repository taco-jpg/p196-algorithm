import P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete 9-input imported SAME seventh-seed contract. -/
example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hSixth : ElevenElevenSixthCases u L 7)
    (hG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = 2) :
    let v := nextColumns u L
    let r := nextColumns v L
    ElevenElevenSixthCases u L 7 ∧
    u 6 = 5 ∧ v 6 = 10 ∧ r 6 = 1 ∧
    carry u (L - 7) = 0 ∧ carry v (L - 7) = 0 ∧ carry r (L - 7) = 0 := by
  exact physical_seven_two_next_seed u L hu hL hcU hcV hcR hSixth hG6

/-- Complete 15-input imported SAME-history obstruction. -/
example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 7 ≤ K)
    (hAncestor : ElevenElevenAncestorSixth s q u J K L)
    (hSixth : ElevenElevenSixthCases u L 7)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = 2) : False := by
  exact physical_eleven_eleven_seven_two_impossible
    s q u J K L hq hu hK hAncestor hSixth hcU hcV hcR hG6

#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction.physical_seven_two_next_seed
#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSevenTwoObstruction.physical_eleven_eleven_seven_two_impossible
