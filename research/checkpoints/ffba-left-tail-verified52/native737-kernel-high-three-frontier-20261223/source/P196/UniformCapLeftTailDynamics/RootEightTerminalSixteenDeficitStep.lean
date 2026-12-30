import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete accepted deficit cut gives natural residual state10.
The same terminal16 suffix is retained, including the empty-output border.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseTwentySevenTenFiveDeficit
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenDeficitStep

theorem terminal16_deficit_step
    (U : List Nat) (b : Nat) (hb : 0<b)
    (hState : Terminal16State ((b-1)::U) b) :
    Terminal16State U 10 := by
  obtain ⟨F,i,p,hF,hi,hBalance,hMap⟩ := hState
  have hNonempty : U++[16]≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hEmpty
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hScan : phase38Scan F i p=(b-1)::(U++[16]) := by
    simpa only [List.cons_append] using hMap.symm
  obtain ⟨A,_,hA,_,_,hReverse,hCut⟩ :=
    scan_deficit_one_step F (U++[16]) i p b hF hi hNonempty hb hBalance hScan
  refine ⟨A,1,9,hA,by decide,?_,hCut⟩
  simpa only [hReverse] using (show (9 : Nat)+1=10+0 from rfl)

#print axioms terminal16_deficit_step
end TerminalSixteenDeficitStep
end UniformCapLeftTailDynamics
