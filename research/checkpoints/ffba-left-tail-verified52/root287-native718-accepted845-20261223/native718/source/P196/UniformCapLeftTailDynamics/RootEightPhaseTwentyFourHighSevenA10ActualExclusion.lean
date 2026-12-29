import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyHighSevenA7SourceCertificate
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenA10ActualPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenFifteenSameTailTerminalState

/-! Actual A10 exclusion from the SAME B/E/S/A/P complete maps.
The entire original low-three physical return is the first conjunct.
The nine-cell Q25 prefix supplies the source-length bound; the two terminal
states retain the literal terminal13 and terminal4/10 paddings.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourLowNineActualRestriction
open PhaseTwentyFourHighSevenA16ActualExclusion
open PhaseTwentyTwentyFourHighSevenA10PrefixCertificate
open PhaseTwentyTwentyFourHighSevenA10ActualPrefix
open PhaseFifteenNineteenHeadSamePredecessor
open PhaseFourteenFifteenSameTailTerminalState
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyHighSevenA7SourceCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyFourHighSevenA10ActualExclusion

private theorem terminal4_fourteen_tail_impossible
    (B : List Nat) (hB : bounded B)
    (hHead : B.headD 0=14)
    (hTail : exitCarry B.tail.reverse 1=1)
    (hState : Terminal16State B 4) : False := by
  cases B with
  | nil =>
    exact (by decide : (0:Nat)≠14) hHead
  | cons b C =>
    have hb : b=14 := by simpa only [List.headD_cons] using hHead
    subst b
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem 14 hx)
    have hCr : exitCarry C.reverse 1=1 := by
      simpa only [List.tail_cons] using hTail
    exact terminal16_excess_reverse_impossible C 4 hState hC hCr

theorem returning_head_seven_A10_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    LowThreeActualWholeResult Q R ∧
      (Q 21).take 4≠[7,10,10,10] := by
  have hPrior : LowThreeActualWholeResult Q R :=
    returning_head_seven_three_low_complete_words Q h R h29 h7
  refine ⟨hPrior,?_⟩
  intro hA4
  have hA7 := (returning_head_seven_A10_seven Q h R h29 h7 hA4).2
  have hFour := hPrior.1.1
  have hNoEight := hFour.1
  have hEight := hNoEight.1
  have hSix := hEight.1
  have hExcluded := hSix.1
  have hBadParent := hExcluded.1
  have hActual := hBadParent.1
  have hGlobal := hActual.1.1
  have hEarly := hGlobal.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with ⟨hGS,_,hA,_,_,_,_,_,_,_,_⟩
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    intro x hx
    exact hStep.1 x (List.mem_append_left _ hx)
  obtain ⟨d,Vold,_,h25old,hSr,hAr,hPr,h20,h22,h24,_,_⟩ := hActual.2.2.2
  obtain ⟨B,hTrace,h19same⟩ := hEarly.1.2
  have hBstate : Terminal16State B 4 :=
    (phase15_trace_same_tail_terminal16 Q h B hTrace).2
  have hSame := phase15_head13_same_phase16_phase18_sources Q B hTrace h19same
  rcases hSame with
    ⟨_,_,_,hB,_,_,_,hBr,hGB,_,h17,hE,h18bound,_,h18word,
      _,hEr,_,_,hPairs,_,_,_,h18⟩
  have hGE : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [h18word] using h18bound
  have h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [PhaseSixteenPrefix.phase16Prefix,paddedScan] using h17.symm
  have hHeads :
      ((Q 17).headD 0=4 ∧ B.headD 0=10) ∨
      ((Q 17).headD 0=9 ∧ B.headD 0=12) := by
    rcases hPairs with h10 | h14 | h12
    · exact Or.inl ⟨h10.1,h10.2.1⟩
    · exact False.elim
        (terminal4_fourteen_tail_impossible B hB h14.2.1 h14.2.2 hBstate)
    · exact Or.inr ⟨h12.1,h12.2.1⟩
  have hEstate : Terminal16State (Q 17++[13]) 3 := by
    have hs := padded_terminal16_state
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) (Q 17)
      0 1 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1)
      4 3 hGB (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) h16.symm
    simpa only [Nat.reduceAdd] using hs
  have hSstate : Terminal16State (Q 19++[4,10]) 3 := by
    have hs := padded_terminal16_state
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) (Q 19++[4])
      0 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0)
      2 3 hGE (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) h18.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have hSY : bounded (Q 19++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hS x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  obtain ⟨k,W,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hWords⟩ := hPrior.2
  obtain ⟨ys,V,hy,h25nine⟩ :=
    three_words_nine_prefix (Q 25) (Q 27) W Y hWords
  have hys9 : ys.length=9 := (a10_nine_target_properties ys hy).1
  have h25len := congrArg List.length h25nine
  simp only [List.length_append,hys9] at h25len
  have h24Q : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] :=
    h24.trans (congrArg (fun X : List Nat => X++[4]) h25old.symm)
  have h16len := congrArg List.length h16
  have h18len := congrArg List.length h18
  have h20len := congrArg List.length h20
  have h22len := congrArg List.length h22
  have h24len := congrArg List.length h24Q
  rw [padded_scan_length,
    PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at
    h16len h18len h20len h22len h24len
  simp only [List.length_append,List.length_cons,List.length_nil] at
    h18len h20len h22len h24len
  have hB7 : 7≤B.length := by omega
  exact complete_phase16_phase18_phase20_A7_impossible
    B (Q 17) (Q 19) (Q 21) [4,10] hB hE hS hGB hGE hGS hBr hEr hSr
    hHeads (head_thirteen_seed (Q 19) h19) hBstate hEstate hSY hSstate hB7 hA7
    h16 h18 h20

#print axioms terminal4_fourteen_tail_impossible
#print axioms returning_head_seven_A10_rejected
end PhaseTwentyFourHighSevenA10ActualExclusion
end UniformCapLeftTailDynamics
