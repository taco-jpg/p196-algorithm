import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The c6/fifteen phase4 and phase6 records are incompatible.
The exact phase4 map and the SAME target K reverse1=0 already force
a forbidden deficit at terminal state8. The two-map consumer retains
the original phase6 source suffix [10,13] and target suffix [4].
No assumption on the first cell of R is required.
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
namespace B581PhaseFourFifteenSixExclusion

theorem phase4_terminal_eight_target_reverse_zero_impossible
    (V K : List Nat)
    (hState : Terminal16State V 8)
    (hData : AlignedPaddedState V (K++[10]) 1 1 1 3 4 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
      K++[10])
    (hKReverse : exitCarry K.reverse 1=0) :
    False := by
  cases K with
  | nil =>
    have hImpossible : (1 : Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hKReverse
    omega
  | cons k J =>
    have hVNonempty : V≠[] := by
      intro hEmpty
      have hSource := hData.source_reverse
      simp only [hEmpty,List.reverse_nil,exitCarry] at hSource
      omega
    obtain ⟨x,T,a,M,s,hWord,hx,hT,hsDef,hs,haDef,hForm,ha,hM,hMForm⟩ :=
      aligned_first_cell V
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 1
        hData.source_bounded hData.image_bounded rfl hVNonempty
    let u := exitCarry M.reverse 1
    have hu : u≤1 := exit_bound M.reverse 1 (by decide)
      (fun z hz => hM z (List.mem_reverse.mp hz))
    let r := exitCarry J.reverse 1
    have hKCell : (k+r)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hKReverse
    have hSourceCell : (x+s)/10=0 := by
      simpa only [hWord,List.reverse_cons,exit_append,exitCarry,←hsDef]
        using hData.source_reverse
    have hImageReverse :
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1=
        (a+u)/10 := by
      simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
    have hHead : a%10+(3+(a+u)/10)=k := by
      have h := congrArg (fun W : List Nat => W.headD 0) hMap
      simpa only [hImageReverse,hForm,padded_scan_cons,List.cons_append,
        List.headD_cons,Nat.add_zero] using h
    have hBound := (terminal16_head_bounds V 8 hState).1
    have hxLower : 8≤x+1 := by
      simpa only [hWord,List.cons_append,List.headD_cons] using hBound
    have hValues : x=7 ∧ s=0 ∧ a=15 ∧ k=9 := by omega
    obtain ⟨hX,hS,hA,hK⟩ := hValues
    have hReverseT : exitCarry T.reverse 1=0 := hsDef.symm.trans hS
    have hDeficit : Terminal16State ((8-1)::T) 8 := by
      simpa only [hWord,hX,Nat.reduceSub] using hState
    exact terminal16_deficit_reverse_zero_impossible T 8
      (by decide) hDeficit hReverseT

theorem phase4_eight_phase6_three_impossible
    (V K R : List Nat)
    (hVState : Terminal16State V 8)
    (hVData : AlignedPaddedState V (K++[10]) 1 1 1 3 4 0)
    (hVMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
      K++[10])
    (hKState : Terminal16State (K++[10,13]) 3)
    (hKData : AlignedPaddedState K (R++[4]) 0 1 0 6 2 0)
    (hKMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0) 2=
      R++[4]) :
    False :=
  phase4_terminal_eight_target_reverse_zero_impossible
    V K hVState hVData hVMap hKData.source_reverse

#print axioms phase4_terminal_eight_target_reverse_zero_impossible
#print axioms phase4_eight_phase6_three_impossible
end B581PhaseFourFifteenSixExclusion
end UniformCapLeftTailDynamics
