import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Exact removal of a9 after an excess cell, retaining the excess marker.
The conclusion has prefix10 at state0; it does not assign a natural state
to the bare signed-minus-one residual. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TerminalSixteenExcessNineReduction

theorem terminal16_excess_nine_reduce
    (U : List Nat) (b : Nat)
    (hState : Terminal16State ((b+10)::9::U) b) :
    Terminal16State (10::U) 0 := by
  obtain ⟨F,i,p,hF,hi,hBalance,hMap⟩ := hState
  have hU : U++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hMapF : phase38Scan F i p=(b+10)::((9::U)++[16]) := by
    simpa only [List.cons_append] using hMap.symm
  obtain ⟨G,hG,hGr,hGmap⟩ :=
    o17_scan_excess_ten_step F ((9::U)++[16]) i p b hF hi
      (by intro hz; cases hz) hBalance hMapF
  have hNine : phase38Scan G 0 0=9::(U++[16]) := by
    simpa only [List.cons_append] using hGmap.symm
  obtain ⟨g,A,hShape,hg,hA,_,hr,hHead,hCut⟩ :=
    zero_terminal_nonterminal_step G (U++[16]) 0 0 9 hG (by decide) hU hNine
  have hMod : g%10=9 := by
    simpa only [Nat.add_zero] using hHead.symm
  have hgNine : g=9 := by omega
  have hReverse : (g+exitCarry A.reverse 0)/10=1 := by
    simpa only [hShape,List.reverse_cons,exit_append,exitCarry] using hGr
  have hAr : exitCarry A.reverse 0=1 := by omega
  have hAmap : U++[16]=phase38Scan A 0 0 := by
    simpa only [hgNine,hAr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
  have hNewBound : bounded (9::A) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hA x hx
  have hNewReverse : exitCarry (9::A).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hAr,Nat.reduceAdd,Nat.reduceDiv]
  refine ⟨9::A,0,1,hNewBound,by decide,?_,?_⟩
  · rw [hNewReverse]
  · calc
      (10::U)++[16]=10::(U++[16]) := rfl
      _=10::phase38Scan A 0 0 := congrArg (fun X : List Nat => 10::X) hAmap
      _=phase38Scan (9::A) 0 1 := by
        rw [phase38_scan_cons,hAr]

#print axioms terminal16_excess_nine_reduce
end TerminalSixteenExcessNineReduction
end UniformCapLeftTailDynamics
