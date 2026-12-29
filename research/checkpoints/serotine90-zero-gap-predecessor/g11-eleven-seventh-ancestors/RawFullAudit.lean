import P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete8-input SAME B->S bound, with both entire prior contracts. -/
example
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 7 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : nextColumns b H 4 = 14)
    (hS5 : nextColumns b H 5 = 7) :
    FiveSevenFourGrowingIncoming b H ∧ TenElevenGrowingPorts b H ∧
    b 5 = 2 + 9 * carry b (H - 5) ∧
    carry b 6 = carry b (H - 5) ∧
    (1 ≤ nextColumns b H 6 ∧ nextColumns b H 6 ≤ 12) := by
  exact growing_fourteen_seven_next_ports b H hb hH hPrior hPorts hS4 hS5

/-- Complete16-input SAME S/Q/U classification, preserving all supplied results. -/
example
    (s q u : Nat → Nat) (J K L g5 : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K)
    (hAncestor : ElevenElevenAncestorSixth s q u J K L)
    (hSixth : ElevenElevenSixthCases u L g5)
    (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0)
    (hS6 : 1 ≤ s 6 ∧ s 6 ≤ 12) :
    ElevenElevenAncestorSixth s q u J K L ∧ ElevenElevenSixthCases u L g5 ∧
    (1 ≤ s 6 ∧ s 6 ≤ 12) ∧ ElevenElevenSeventhAncestorCases s q u J K g5 := by
  exact physical_eleven_eleven_seventh_ancestors
    s q u J K L g5 hs hq hu hK hAncestor hSixth hcU hcV hS6

#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors.growing_fourteen_seven_next_ports
#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors.physical_eleven_eleven_seventh_ancestors
