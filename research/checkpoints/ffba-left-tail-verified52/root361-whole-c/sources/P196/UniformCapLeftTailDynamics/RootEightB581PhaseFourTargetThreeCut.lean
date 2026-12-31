import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Common phase4 cut at target3. The terminal state is on D itself:
no source suffix is introduced. The source reverse1 and image reverse1
remain independent, and the residual map is the original complete scan.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourTargetThreeCut

theorem phase4_terminal_zero_target_three_cut
    (D Z : List Nat) (hZNonempty : Z≠[])
    (hState : Terminal16State D 0)
    (hData : AlignedPaddedState D (3::Z) 0 1 1 4 4 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1) 4=
      3::Z) :
    ∃ H, D=4::H ∧ Terminal16State H 4 ∧
      AlignedPaddedState H Z 0 1 1 10 4 1 ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 1=0 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) 1 1 9 4=Z := by
  have hDNonempty : D≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_cons] at hLength
    have hZLength : Z.length=0 := by omega
    exact hZNonempty (List.length_eq_zero.mp hZLength)
  obtain ⟨x,H,a,M,s,hWord,hx,hH,hsDef,hs,haDef,hForm,ha,hM,hMForm⟩ :=
    aligned_first_cell D
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 0
      hData.source_bounded hData.image_bounded rfl hDNonempty
  let v := exitCarry M.reverse 1
  have hvDef : v=exitCarry M.reverse 1 := rfl
  have hv : v≤1 := exit_bound M.reverse 1 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,←hsDef]
      using hData.source_reverse
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1=
        (a+v)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,v]
  have hHead : (a+1)%10+(3+(a+v)/10)=3 := by
    have h := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hImageReverse,hForm,padded_scan_cons,List.headD_cons] using h
  have hValues : x=4 ∧ s=1 ∧ a=9 ∧ v=0 := by omega
  obtain ⟨hX,hS,hA,hV⟩ := hValues
  have hReverseH : exitCarry H.reverse 1=1 := hsDef.symm.trans hS
  have hMShape : M=N152CarrySeparation.NeutralRunInverse.aligned H 0 1 := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
  have hImageH : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) := by
    simpa only [hMShape] using hM
  have hImageReverseH : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 1=0 := by
    simpa only [hMShape] using hvDef.symm.trans hV
  have hTailM : paddedScan M 1 1 9 4=Z := by
    have h := congrArg List.tail hMap
    simpa only [hForm,padded_scan_cons,List.tail_cons,←hvDef,hA,hV,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
  have hTailMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) 1 1 9 4=Z := by
    simpa only [hMShape] using hTailM
  have hStateH : Terminal16State H 4 :=
    terminal16_normal_step H 0 4
      (by simpa only [hWord,hX] using hState) (by decide) (by decide)
  have hNext : AlignedPaddedState H Z 0 1 1 10 4 1 :=
    { source_bounded := hH
      image_bounded := hImageH
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverseH
      source_reverse_bit := by decide
      scan := ⟨1,9,by decide,by omega,hTailMap⟩ }
  exact ⟨H,by simpa only [hX] using hWord,hStateH,hNext,hImageReverseH,hTailMap⟩

#print axioms phase4_terminal_zero_target_three_cut
end B581PhaseFourTargetThreeCut
end UniformCapLeftTailDynamics
