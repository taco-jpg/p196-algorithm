import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.Orbit95
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.EightEndsPart0
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.EightEndsPart1
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.EightEndsPart2
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.EightEndsPart3

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- An invariant must distinguish admissible words agreeing on the entire stated record. -/
theorem excludesEightEnds {A : Word → Prop} (I : Invariant A) : ¬ Stable 8 1 9 27 A := by
  intro stable
  have initial := actual95 I
  have r0 := stable _ _ tradeEightEnds0.1 tradeEightEnds0.2.1 tradeEightEnds0.2.2 initial
  have h1 := along I _ _ stepsEightEnds0_check r0 ⟨[6,10,7,4,4,4,8,11,10,13,10,11,15,10,7,5,7,9,10,16,17,10,8], none⟩ (by decide +kernel)
  have r1 := stable _ _ tradeEightEnds1.1 tradeEightEnds1.2.1 tradeEightEnds1.2.2 h1
  have h2 := along I _ _ stepsEightEnds1_check r1 ⟨[4,4,6,14,16,16,16,11,5,6,7,5,10,9,7,7,7,5,11,6,12,8,9], some 16⟩ (by decide +kernel)
  have r2 := stable _ _ tradeEightEnds2.1 tradeEightEnds2.2.1 tradeEightEnds2.2.2 h2
  have h3 := along I _ _ stepsEightEnds2_check r2 ⟨[16,17,7,0,10,10,9,8,4,2,9,11,10,2,6,10,10,3,6,8,10,17,0], some 6⟩ (by decide +kernel)
  have r3 := stable _ _ tradeEightEnds3.1 tradeEightEnds3.2.1 tradeEightEnds3.2.2 h3
  have h4 := along I _ _ stepsEightEnds3_check r3 ⟨[7,15,15,7,1,2,0,18,12,6,8,7,3,12,1,3,2,4,9,14,9,9,8,6], none⟩ (by decide +kernel)
  have r4 := stable _ _ tradeEightEnds4.1 tradeEightEnds4.2.1 tradeEightEnds4.2.2 h4
  have h5 := along I _ _ stepsEightEnds4_check r4 ⟨[6,8,4,8,8,6,5,9,13,8,10,11,8,11,12,11,10,13,18,17,18,9,7,11], some 6⟩ (by decide +kernel)
  have r5 := stable _ _ tradeEightEnds5.1 tradeEightEnds5.2.1 tradeEightEnds5.2.2 h5
  have h6 := along I _ _ stepsEightEnds5_check r5 ⟨[3,10,15,15,14,10,5,1,16,15,10,5,10,9,12,12,5,10,17,16,15,8,7,9,7], none⟩ (by decide +kernel)
  have r6 := stable _ _ tradeEightEnds6.1 tradeEightEnds6.2.1 tradeEightEnds6.2.2 h6
  have h7 := along I _ _ stepsEightEnds6_check r6 ⟨[7,1,12,12,10,1,11,3,13,12,2,0,6,5,12,0,12,1,16,14,11,17,14,18,14], none⟩ (by decide +kernel)
  have r7 := stable _ _ tradeEightEnds7.1 tradeEightEnds7.2.1 tradeEightEnds7.2.2 h7
  exact impossible I _ _ stepsEightEnds7_check r7

#print axioms excludesEightEnds

end Fusion196.LocalCounts
