import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! A bounded model of the complete raw c7 phase32/34/36 constraints.
No actual ReturningLeftCap or aligned predecessor R is asserted.
Source-only until the recorded native compile/kernel replay/audit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyTwoSevenElevenCompleteRawWitness

theorem seven_complete_raw_maps_consistent :
    ∃ L A C G H E Z D : List Nat,
      bounded L ∧
      bounded A ∧
      bounded C ∧
      bounded G ∧
      bounded H ∧
      bounded E ∧
      bounded Z ∧
      bounded D ∧
      phase32AfterSecond L 10 1=(10::18::17::14::7::11::C)++[16] ∧
      exitCarry A.reverse 0=1 ∧
      phase38Scan A 0 0=C++[16] ∧
      exitCarry C.reverse 1=0 ∧
      G=aligned C 1 1 ∧
      exitCarry H.reverse 1=1 ∧
      exitCarry H 0=1 ∧
      paddedScan G 0 1 ((2+exitCarry G.reverse 1)%10) 4=H++[10] ∧
      E=9::H ∧
      exitCarry E 0=1 ∧
      exitCarry E.reverse 1=1 ∧
      Z=aligned E 0 1 ∧
      exitCarry D.reverse 0=0 ∧
      exitCarry D 1=0 ∧
      D++[4]=paddedScan Z 1 0 ((15+exitCarry Z.reverse 0)%10) 2 := by
  refine ⟨[18,18,8,6,1,9,9,14,4,8],[9,14,4,8],[9,4,9,12],[9,10,9,5],[12,0,0,15],[9,12,0,0,15],[9,4,1,1,11],[5,14,5,2,3],?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx
    simp only [List.mem_cons,List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals rfl

#print axioms seven_complete_raw_maps_consistent

end PhaseThirtyTwoSevenElevenCompleteRawWitness
end UniformCapLeftTailDynamics
