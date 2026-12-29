import P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhTerminal

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhTerminal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : ElevenElevenTerminalSixth g N)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    ElevenElevenTerminalSeventhResult g N
      (nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6) := by
  exact terminal_eleven_eleven_seventh g N hg hN hcG hcE hcB hOld hD6

#print axioms P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhTerminal.terminal_eleven_eleven_seventh
