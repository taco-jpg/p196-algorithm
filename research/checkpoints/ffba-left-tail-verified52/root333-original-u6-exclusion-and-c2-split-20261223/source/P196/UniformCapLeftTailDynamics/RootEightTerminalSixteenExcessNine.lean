import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! An exact nine after a terminal excess can be contracted.
The same bounded source tail and final16 are retained. This supplies
the subsequent low-cell transport needed by the phase2 U9 branch.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenExcessNine

theorem terminal16_excess_nine_contract
    (U : List Nat) (b : Nat)
    (hState : Terminal16State ((b+10)::9::U) b) :
    Terminal16State ((b+10)::U) b := by
  obtain ⟨F,i,p,hF,hi,hBalance,hMap⟩ := hState
  have hExact : phase38Scan F i p=(b+10)::((9::U)++[16]) := by
    simpa only [List.cons_append] using hMap.symm
  obtain ⟨G,hG,hGReverse,hGMap⟩ :=
    o17_scan_excess_ten_step F ((9::U)++[16]) i p b
      hF hi (by simp) hBalance hExact
  have hNine : phase38Scan G 0 0=9::(U++[16]) := by
    simpa only [List.cons_append] using hGMap.symm
  obtain ⟨g,A,hWord,hg,hA,hNext,hr,hHead,hCut⟩ :=
    zero_terminal_nonterminal_step G (U++[16]) 0 0 9
      hG (by decide) (by simp) hNine
  have hReverse : (g+exitCarry A.reverse 0)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hGReverse
  have hGValue : g=9 := by omega
  have hAReverse : exitCarry A.reverse 0=1 := by omega
  have hTail : U++[16]=phase38Scan A 0 0 := by
    simpa only [hGValue,hAReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hCut
  have hSource : bounded (9::A) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      decide
    · exact hA x hx
  have hNewReverse : exitCarry (9::A).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hAReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hNewHead : 9+(b+1)=b+10 := by omega
  refine ⟨9::A,0,b+1,hSource,by decide,?_,?_⟩
  · simp only [hNewReverse,Nat.add_zero]
  · simpa only [List.cons_append,phase38_scan_cons,hAReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hNewHead]
      using congrArg (fun W : List Nat => (b+10)::W) hTail

theorem terminal16_excess_nine_low_step
    (U : List Nat) (b y : Nat) (hy : y≤8)
    (hState : Terminal16State ((b+10)::9::y::U) b) :
    Terminal16State U (y+1) := by
  exact terminal16_excess_low_including_zero_step U b y hy
    (terminal16_excess_nine_contract (y::U) b hState)

#print axioms terminal16_excess_nine_contract
#print axioms terminal16_excess_nine_low_step
end TerminalSixteenExcessNine
end UniformCapLeftTailDynamics
