import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.Orbit95
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.PhaseFourPart0
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.PhaseFourPart1
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.PhaseFourPart2
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.PhaseFourPart3
import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.PhaseFourPart4

/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-- An invariant must distinguish admissible words agreeing on the entire stated record. -/
theorem excludesPhaseFour {A : Word → Prop} (I : Invariant A) : ¬ Stable 4 4 9999 20 A := by
  intro stable
  have initial := actual95 I
  have r0 := stable _ _ tradePhaseFour0.1 tradePhaseFour0.2.1 tradePhaseFour0.2.2 initial
  have h1 := along I _ _ stepsPhaseFour0_check r0 ⟨[6,10,7,4,4,4,9,11,7,12,14,10,10,13,10,4,7,9,10,16,17,10,8], none⟩ (by decide +kernel)
  have r1 := stable _ _ tradePhaseFour1.1 tradePhaseFour1.2.1 tradePhaseFour1.2.2 h1
  have h2 := along I _ _ stepsPhaseFour1_check r1 ⟨[8,8,13,9,9,12,1,0,16,16,18,4,0,5,13,6,9,1,1,16,4,18,9], some 12⟩ (by decide +kernel)
  have r2 := stable _ _ tradePhaseFour2.1 tradePhaseFour2.2.1 tradePhaseFour2.2.2 h2
  have h3 := along I _ _ stepsPhaseFour2_check r2 ⟨[16,17,6,9,9,3,2,1,13,14,17,9,0,11,6,14,9,4,4,12,10,17,0], some 6⟩ (by decide +kernel)
  have r3 := stable _ _ tradePhaseFour3.1 tradePhaseFour3.2.1 tradePhaseFour3.2.2 h3
  have h4 := along I _ _ stepsPhaseFour3_check r3 ⟨[7,15,14,15,9,2,8,11,4,13,5,3,5,9,13,7,9,14,8,7,4,9,8,6], none⟩ (by decide +kernel)
  have r4 := stable _ _ tradePhaseFour4.1 tradePhaseFour4.2.1 tradePhaseFour4.2.2 h4
  have h5 := along I _ _ stepsPhaseFour4_check r4 ⟨[3,10,13,14,15,7,9,11,9,12,12,14,14,10,7,10,9,11,12,10,14,15,12,6,6], none⟩ (by decide +kernel)
  have r5 := stable _ _ tradePhaseFour5.1 tradePhaseFour5.2.1 tradePhaseFour5.2.2 h5
  have h6 := along I _ _ stepsPhaseFour5_check r5 ⟨[14,2,17,1,4,13,9,7,0,8,12,4,0,12,13,1,1,4,12,4,1,5,12,7,6], none⟩ (by decide +kernel)
  have r6 := stable _ _ tradePhaseFour6.1 tradePhaseFour6.2.1 tradePhaseFour6.2.2 h6
  have h7 := along I _ _ stepsPhaseFour6_check r6 ⟨[10,15,0,9,5,10,14,14,8,6,14,10,10,16,7,14,15,17,2,15,10,12,17,1,8], some 6⟩ (by decide +kernel)
  have r7 := stable _ _ tradePhaseFour7.1 tradePhaseFour7.2.1 tradePhaseFour7.2.2 h7
  have h8 := along I _ _ stepsPhaseFour7_check r7 ⟨[1,7,6,9,14,6,6,6,2,8,14,12,13,14,11,10,11,14,10,8,7,4,11,9,9,14], none⟩ (by decide +kernel)
  have r8 := stable _ _ tradePhaseFour8.1 tradePhaseFour8.2.1 tradePhaseFour8.2.2 h8
  have h9 := along I _ _ stepsPhaseFour8_check r8 ⟨[2,14,13,9,8,13,12,12,4,17,9,6,8,10,1,17,14,9,3,2,4,10,4,0,0,10], none⟩ (by decide +kernel)
  have r9 := stable _ _ tradePhaseFour9.1 tradePhaseFour9.2.1 tradePhaseFour9.2.2 h9
  exact impossible I _ _ stepsPhaseFour9_check r9

#print axioms excludesPhaseFour

end Fusion196.LocalCounts
