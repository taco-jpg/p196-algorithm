import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact complete-map next steps in the B581 Q9 two/five lane.
The original source terminal suffix [16,16] and target suffix [10]
remain literal. No target reverse endpoint is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveNext

theorem q9_two_five_three_next
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hTerminal : Terminal16State (X++[16,16]) 4)
    (hReverse : exitCarry X.reverse 1=1)
    (hMap :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
        (3::R)++[10]) :
    ∃ T, X=10::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
      exitCarry T.reverse 1=1 ∧
      Terminal16State (T++[16,16]) 6 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
        R++[10] := by
  have hInitial : AlignedPaddedState X (3::(R++[10])) 0 1 1 2 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,
        1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1,
        by decide,by omega,
        by simpa only [List.cons_append] using hMap⟩ }
  have hNonempty : R++[10]≠[] := by
    intro hNil
    have hLength := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨x,T,s,k,hXform,hxBound,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step X (R++[10]) 0 1 1 2 4 1 1
      hInitial hNonempty (by decide) (by decide)
  have hUpper := (terminal16_head_bounds (X++[16,16]) 4 hTerminal).2
  have hxUpper : x≤14 := by
    simpa only [hXform,List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper
  have hEquation : 2*x+s=1+9*k+20 := by
    simpa only [Nat.add_zero,Nat.reduceMul] using hCell
  have hValues : x=10 ∧ s=1 := by omega
  obtain ⟨hxTen,hsOne⟩ := hValues
  have hXten : X=10::T := by
    simpa only [hxTen] using hXform
  have hT : bounded T := hNext.source_bounded
  have hTreverse : exitCarry T.reverse 1=1 :=
    hNext.source_reverse.trans hsOne
  let H := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hH : bounded H := hNext.image_bounded
  have hU : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun a ha => hH a (List.mem_reverse.mp ha))
  have hImageForm :
      N152CarrySeparation.NeutralRunInverse.aligned X 0 1=1::H := by
    simp only [hXten,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hTreverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,H]
  have hOriginalCons :
      ((1+1)%10+(1+exitCarry (1::H).reverse 1))::
        paddedScan H ((1+1)/10) 1
          ((1+exitCarry H.reverse 1)%10) 4=
        3::(R++[10]) := by
    simpa only [hImageForm,padded_scan_cons,List.cons_append] using hMap
  have hPad : (1+exitCarry H.reverse 1)%10=
      1+exitCarry H.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hTailMap :
      paddedScan H 0 1 (1+exitCarry H.reverse 1) 4=R++[10] := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hPad] using
      (List.cons.inj hOriginalCons).2
  have hTerminalTen : Terminal16State (10::(T++[16,16])) 4 := by
    simpa only [hXten,List.cons_append] using hTerminal
  have hTailTerminal : Terminal16State (T++[16,16]) 6 :=
    terminal16_normal_step (T++[16,16]) 4 10 hTerminalTen
      (by decide) (by decide)
  exact ⟨T,hXten,hT,hH,hTreverse,hTailTerminal,hTailMap⟩

theorem q9_two_five_seven_next
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hTerminal : Terminal16State (X++[16,16]) 4)
    (hReverse : exitCarry X.reverse 1=1)
    (hMap :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
        (7::R)++[10]) :
    ∃ T, X=12::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
      exitCarry T.reverse 1=1 ∧
      Terminal16State (T++[16,16]) 8 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=
        R++[10] := by
  have hInitial : AlignedPaddedState X (7::(R++[10])) 0 1 1 2 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,
        1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1,
        by decide,by omega,
        by simpa only [List.cons_append] using hMap⟩ }
  have hNonempty : R++[10]≠[] := by
    intro hNil
    have hLength := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨x,T,s,k,hXform,hxBound,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step X (R++[10]) 0 1 1 2 4 1 5
      hInitial hNonempty (by decide) (by decide)
  have hUpper := (terminal16_head_bounds (X++[16,16]) 4 hTerminal).2
  have hxUpper : x≤14 := by
    simpa only [hXform,List.cons_append,List.headD_cons,Nat.reduceAdd] using hUpper
  have hEquation : 2*x+s=5+9*k+20 := by
    simpa only [Nat.add_zero,Nat.reduceMul] using hCell
  have hValues : x=12 ∧ s=1 := by omega
  obtain ⟨hxTwelve,hsOne⟩ := hValues
  have hXtwelve : X=12::T := by
    simpa only [hxTwelve] using hXform
  have hT : bounded T := hNext.source_bounded
  have hTreverse : exitCarry T.reverse 1=1 :=
    hNext.source_reverse.trans hsOne
  let H := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hH : bounded H := hNext.image_bounded
  have hU : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun a ha => hH a (List.mem_reverse.mp ha))
  have hImageForm :
      N152CarrySeparation.NeutralRunInverse.aligned X 0 1=5::H := by
    simp only [hXtwelve,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hTreverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,H]
  have hOriginalCons :
      ((5+1)%10+(1+exitCarry (5::H).reverse 1))::
        paddedScan H ((5+1)/10) 1
          ((5+exitCarry H.reverse 1)%10) 4=
        7::(R++[10]) := by
    simpa only [hImageForm,padded_scan_cons,List.cons_append] using hMap
  have hPad : (5+exitCarry H.reverse 1)%10=
      5+exitCarry H.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hTailMap :
      paddedScan H 0 1 (5+exitCarry H.reverse 1) 4=R++[10] := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hPad] using
      (List.cons.inj hOriginalCons).2
  have hTerminalTwelve : Terminal16State (12::(T++[16,16])) 4 := by
    simpa only [hXtwelve,List.cons_append] using hTerminal
  have hTailTerminal : Terminal16State (T++[16,16]) 8 :=
    terminal16_normal_step (T++[16,16]) 4 12 hTerminalTwelve
      (by decide) (by decide)
  exact ⟨T,hXtwelve,hT,hH,hTreverse,hTailTerminal,hTailMap⟩

#print axioms q9_two_five_three_next
#print axioms q9_two_five_seven_next
end B581Q9TwoFiveNext
end UniformCapLeftTailDynamics
