import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSevenTwelveSevenCut

/-! Preserve the same earlier source after the forced Q5 fourth5.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseThreeFiveSameWordPredecessor
open B581PhaseFourSevenTwelveSevenCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSevenTwelveSevenFiveCut

theorem three_five_seven_twelve_seven_five_complete_cut
    (Q : Nat → List Nat) (X : List Nat)
    (hThree : ThreeFiveSameWordData Q)
    (hQ5 : Q 5=7::12::7::5::X) :
    ∃ D, Q 3=12::12::10::6::D ∧ Terminal16State D 0 ∧
      AlignedPaddedState D (X++[10]) 0 1 1 4 4 0 ∧
      paddedScan (aligned D 0 1) 1 1
        (3+exitCarry (aligned D 0 1).reverse 1) 4=X++[10] := by
  obtain ⟨G,hQ3,hData⟩ :=
    three_five_seven_twelve_seven_complete_cut Q (5::X) hThree hQ5
  have hMap : AlignedPaddedState G (5::(X++[10])) 1 1 1 1 4 0 := by
    simpa only [List.cons_append] using hData.aligned_map
  obtain ⟨a,D,s,k,hWord,ha,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step G (X++[10]) 1 1 1 1 4 0 4
      hMap (by simp) (by decide) (by decide)
  have hLower : 6≤a+1 := by
    have h := (terminal16_head_bounds G 6 hData.terminal).1
    simpa only [hWord,List.cons_append,List.headD_cons] using h
  have hA : a=6 := by omega
  have hS : s=0 := by omega
  have hState : Terminal16State D 0 :=
    terminal16_normal_step D 6 6
      (by simpa only [hWord,hA] using hData.terminal)
      (by decide) (by decide)
  have hDMap : AlignedPaddedState D (X++[10]) 0 1 1 4 4 0 := by
    simpa only [hS] using hNext
  have hReverse : exitCarry D.reverse 1=0 := hDMap.source_reverse
  have hAligned : aligned G 1 1=13::aligned D 0 1 := by
    simp only [hWord,hA,aligned_cons,hReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hBit : exitCarry (aligned D 0 1).reverse 1≤1 :=
    exit_bound _ 1 (by decide)
      (fun a ha => hDMap.image_bounded a (List.mem_reverse.mp ha))
  have hPad : (13+exitCarry (aligned D 0 1).reverse 1)%10=
      3+exitCarry (aligned D 0 1).reverse 1 := by omega
  have hExact : paddedScan (aligned D 0 1) 1 1
      (3+exitCarry (aligned D 0 1).reverse 1) 4=X++[10] := by
    have h := congrArg List.tail hData.complete_scan
    simpa only [hAligned,padded_scan_cons,List.cons_append,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hPad] using h
  refine ⟨D,?_,hState,hDMap,hExact⟩
  simpa only [hWord,hA] using hQ3

#print axioms three_five_seven_twelve_seven_five_complete_cut
end B581PhaseFourSevenTwelveSevenFiveCut
end UniformCapLeftTailDynamics
