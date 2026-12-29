import P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Complete 9-input imported contract. -/
example
    (g d : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hOld : ElevenGlobalFifthResult g d N) (hG4 : g 4 = 11) :
    ElevenGlobalFifthResult g d N ∧ ElevenElevenTerminalSixth g N := by
  exact terminal_eleven_eleven_sixth_ports g d N hg hN hcG hcE hOld hG4

/-- Complete 9-input imported contract. -/
example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hF : TenElevenFifthResult u L 11 11)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 7 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 16) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 11 11 ∧
    u 4 = 13 ∧ v 4 = 7 ∧ r 4 = 15 ∧
    carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 ∧
    ElevenElevenSixthCases u L (nextColumns r L 5) := by
  exact physical_eleven_eleven_sixth u L hu hL hcU hcV hcR hF hG5

/-- Complete 13-input imported contract. -/
example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hK : 6 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 13) (hU5 : u 5 = 5 ∨ u 5 = 6) :
    ElevenElevenAncestorSixth s q u J K L := by
  exact physical_eleven_eleven_ancestor_sixth s q u J K L hs hq hK hHistory hPorts hU4 hU5

#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts.terminal_eleven_eleven_sixth_ports
#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts.physical_eleven_eleven_sixth
#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts.physical_eleven_eleven_ancestor_sixth
