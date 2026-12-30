import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! Earlier phase4 constraint for the common Q5 prefix7,12,7.
The Q3 terminal state has no appended suffix. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseThreeFiveSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSevenTwelveSevenCut

structure PhaseFourSevenTwelveSevenResidual (G E : List Nat) : Prop where
  terminal : Terminal16State G 6
  aligned_map : AlignedPaddedState G (E++[10]) 1 1 1 1 4 0
  complete_scan : paddedScan (aligned G 1 1) 0 1
    (1+exitCarry (aligned G 1 1).reverse 1) 4=E++[10]

theorem three_five_seven_twelve_seven_complete_cut
    (Q : Nat → List Nat) (E : List Nat)
    (hThree : ThreeFiveSameWordData Q)
    (hQ5 : Q 5=7::12::7::E) :
    ∃ G, Q 3=12::12::10::G ∧ PhaseFourSevenTwelveSevenResidual G E := by
  have hQ5Head : (Q 5).headD 0=7 := by simp only [hQ5,List.headD_cons]
  have hQ3Head : (Q 3).headD 0=12 := by
    rcases hThree.head_rows with ⟨_,hThreeHead⟩ | ⟨hTwelve,_⟩
    · omega
    · exact hTwelve
  have hImage : bounded (aligned (Q 3) 1 1) := by
    simpa only [hThree.alignment] using hThree.four_bounded
  have hExact : paddedScan (aligned (Q 3) 1 1) 0 1
      (1+exitCarry (aligned (Q 3) 1 1).reverse 1) 4=
      7::12::7::(E++[10]) := by
    simpa only [hQ5,List.cons_append] using hThree.same_three_five_map
  have hMap : AlignedPaddedState (Q 3) (7::12::7::(E++[10])) 1 1 1 1 4 1 :=
    { source_bounded := hThree.three_bounded
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hThree.three_reverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry (aligned (Q 3) 1 1).reverse 1,
        by decide,by omega,hExact⟩ }
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step (Q 3) (12::7::(E++[10])) 1 1 1 1 4 1 6
      hMap (by simp) (by decide) (by decide)
  have hX : x=12 := by simpa only [hWord,List.headD_cons] using hQ3Head
  have hS : s=1 := by omega
  have hAState : Terminal16State A 8 :=
    terminal16_normal_step A 4 12
      (by simpa only [hWord,hX] using hThree.terminal_three)
      (by decide) (by decide)
  have hAMap : AlignedPaddedState A (12::7::(E++[10])) 1 1 1 6 4 1 := by
    simpa only [hS] using hAfter
  obtain ⟨y,D,t,j,hAWord,hy,ht,hj,hACell,hNext⟩ :=
    aligned_padded_normal_step A (7::(E++[10])) 1 1 1 6 4 1 6
      hAMap (by simp) (by decide) (by decide)
  have hSecond : (y=12 ∧ t=1) ∨ (y=17 ∧ t=0) := by omega
  rcases hSecond with ⟨hY,hT⟩ | ⟨hY,hT⟩
  · have hDState : Terminal16State D 4 :=
      terminal16_normal_step D 8 12
        (by simpa only [hAWord,hY] using hAState)
        (by decide) (by decide)
    have hDMap : AlignedPaddedState D (7::(E++[10])) 1 1 1 6 4 1 := by
      simpa only [hT] using hNext
    obtain ⟨z,G,u,v,hDWord,hz,hu,hv,hDCell,hLast⟩ :=
      aligned_padded_normal_step D (E++[10]) 1 1 1 6 4 1 1
        hDMap (by simp) (by decide) (by decide)
    have hThird : (z=10 ∧ u=0) ∨ (z=14 ∧ u=1) := by omega
    have hTen : z=10 ∧ u=0 := by
      rcases hThird with hGood | ⟨hFourteen,hOne⟩
      · exact hGood
      · have hExcess : Terminal16State ((4+10)::G) 4 := by
          simpa only [hDWord,hFourteen,Nat.reduceAdd] using hDState
        have hPositive : exitCarry G.reverse 1=1 := by
          simpa only [hOne] using hLast.source_reverse
        exact False.elim (terminal16_excess_reverse_impossible G 4
          hExcess hLast.source_bounded hPositive)
    obtain ⟨hZ,hU⟩ := hTen
    have hGState : Terminal16State G 6 :=
      terminal16_normal_step G 4 10
        (by simpa only [hDWord,hZ] using hDState)
        (by decide) (by decide)
    have hGMap : AlignedPaddedState G (E++[10]) 1 1 1 1 4 0 := by
      simpa only [hU] using hLast
    have hGReverse : exitCarry G.reverse 1=0 := hGMap.source_reverse
    have hQ3Word : Q 3=12::12::10::G := by
      simpa only [hX,hAWord,hY,hDWord,hZ] using hWord
    have hAligned : aligned (Q 3) 1 1=6::6::1::aligned G 1 1 := by
      simp only [hQ3Word,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hGReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned G 1 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun a ha => hGMap.image_bounded a (List.mem_reverse.mp ha))
    have hBits : exitCarry (aligned G 1 1).reverse 1=0 ∨
        exitCarry (aligned G 1 1).reverse 1=1 := by omega
    have hGExact : paddedScan (aligned G 1 1) 0 1
        (1+exitCarry (aligned G 1 1).reverse 1) 4=E++[10] := by
      have h := congrArg (fun L : List Nat => L.drop 3) hExact
      rcases hBits with hI | hI
      all_goals
        simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          List.drop_succ_cons,List.drop_zero] using h
    exact ⟨G,hQ3Word,⟨hGState,hGMap,hGExact⟩⟩
  · have hDState : Terminal16State D 9 :=
      terminal16_normal_step D 8 17
        (by simpa only [hAWord,hY] using hAState)
        (by decide) (by decide)
    have hDMap : AlignedPaddedState D (7::(E++[10])) 1 1 1 6 4 0 := by
      simpa only [hT] using hNext
    obtain ⟨z,G,u,v,hDWord,hz,hu,hv,hDCell,hLast⟩ :=
      aligned_padded_normal_step D (E++[10]) 1 1 1 6 4 0 1
        hDMap (by simp) (by decide) (by decide)
    have hLower : 9≤z+1 := by
      have h := (terminal16_head_bounds D 9 hDState).1
      simpa only [hDWord,List.cons_append,List.headD_cons] using h
    omega

theorem three_five_seven_twelve_seven_zero_impossible
    (Q : Nat → List Nat) (E : List Nat)
    (hThree : ThreeFiveSameWordData Q)
    (hQ5 : Q 5=7::12::7::0::E) : False := by
  obtain ⟨G,hQ3,hData⟩ :=
    three_five_seven_twelve_seven_complete_cut Q (0::E) hThree hQ5
  have hScan : paddedScan (aligned G 1 1) 0 1
      (1+exitCarry (aligned G 1 1).reverse 1) 4=0::(E++[10]) := by
    simpa only [List.cons_append] using hData.complete_scan
  cases G with
  | nil =>
    have h := congrArg List.length hScan
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at h
    omega
  | cons g D =>
    have h := congrArg (fun L : List Nat => L.headD 0) hScan
    simp only [aligned_cons,padded_scan_cons,List.headD_cons,Nat.add_zero] at h
    omega

#print axioms three_five_seven_twelve_seven_complete_cut
#print axioms three_five_seven_twelve_seven_zero_impossible
end B581PhaseFourSevenTwelveSevenCut
end UniformCapLeftTailDynamics
