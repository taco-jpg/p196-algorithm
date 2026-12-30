import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveCut
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveNext
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveSixHeadExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSmallHeadSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor

/-! The two/five next steps on the SAME complete B581 row107 parent.
The original Q/B/n and complete survivor record remain first.
All fixed cuts are independent of n. Source/image reverse carries and
the literal source/target suffixes remain distinct.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseNineElevenSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open B581Row107Q11SurvivorNext B581Row107Q11SurvivorSameWord
open B581Q9TwoFiveCut B581Q9TwoFiveNext B581Q9TwoFiveSixHeadExclusion
open B581Row107PhaseTwelveSmallHeadScalar
open B581Row107PhaseTwelveSmallHeadSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveSameWord

structure B581Q9TwoFiveData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : B581Row107Q11SurvivorData Q B
  q9_prefix : (Q 9).take 10=q9TwoFivePrefix
  q11_prefix : (Q 11).take 10=q11SurvivorSix
  source_bounded : bounded ((Q 9).drop 10)
  image_bounded : bounded
    (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 0 1)
  target_bounded : bounded ((Q 11).drop 10)
  source_terminal_four : Terminal16State (((Q 9).drop 10)++[16,16]) 4
  source_reverse_one : exitCarry ((Q 9).drop 10).reverse 1=1
  complete_phase10_tail :
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 9).drop 10) 0 1) 1 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned
          ((Q 9).drop 10) 0 1).reverse 1) 4=
      (Q 11).drop 10++[10]
  next_steps :
    (∃ V U, (Q 9).drop 10=10::V ∧ (Q 11).drop 10=3::U ∧
      bounded V ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) ∧
      exitCarry V.reverse 1=1 ∧
      Terminal16State (V++[16,16]) 6 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
        U++[10] ∧
      Terminal16State (U++[10,13]) 1 ∧
      AlignedPaddedState U (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0) ∨
    (∃ V U, (Q 9).drop 10=12::V ∧ (Q 11).drop 10=7::U ∧
      bounded V ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) ∧
      exitCarry V.reverse 1=1 ∧
      Terminal16State (V++[16,16]) 8 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
        U++[10] ∧
      Terminal16State (U++[10,13]) 5 ∧
      AlignedPaddedState U (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 1)

def TwoFiveThreeSurvivingHeadCase (x s y : Nat) : Prop :=
  (x=4 ∧ ((s=0 ∧ y=14) ∨ (s=1 ∧ (y=15 ∨ y=16)))) ∨
  (x=8 ∧ s=1 ∧ y=14) ∨
  (x=9 ∧ s=0 ∧ y=15)

theorem closing_b581_row107_q9_two_five_next
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix) :
    ClosingOpeningWholeState Q B n ∧ B581Q9TwoFiveData Q B := by
  have hSurvivor :=
    (closing_b581_row107_survivor_next Q B n hWhole hB9 hC10).2
  have hNine : PhaseNineElevenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1
  rcases hNine with
    ⟨hEarlier,_,hQ9,_,hRow10,_,_,_,hFull,hTerminal,
      _,_,_,_,_,_,_⟩
  have hQ11 : bounded (Q 11) := hEarlier.1.2.2.1
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hEarlier.1.2.1
  let K := (Q 9).drop 10
  let C := (Q 11).drop 10
  have hQ9Split : Q 9=q9TwoFivePrefix++K := by
    dsimp only [K]
    rw [←hQ9Ten,List.take_append_drop]
  have hQ11Split : Q 11=(Q 11).take 10++C :=
    (List.take_append_drop 10 (Q 11)).symm
  have hK : bounded K := by
    intro x hx
    apply hQ9 x
    rw [hQ9Split]
    exact List.mem_append_right _ hx
  have hC : bounded C := by
    intro x hx
    apply hQ11 x
    rw [hQ11Split]
    exact List.mem_append_right _ hx
  have hForward : exitCarry q9TwoFivePrefix 1=0 := by rfl
  have hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) := by
    intro x hx
    apply hImage x
    rw [hQ9Split,aligned_append,hForward]
    exact List.mem_append_right _ hx
  have hMap :
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (q9TwoFivePrefix++K) 1 1)
        0 1
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned
            (q9TwoFivePrefix++K) 1 1).reverse 1) 4=Q 11++[10] :=
    Eq.mp (congrArg (fun W : List Nat =>
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) 0 1
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 1 1).reverse 1) 4=
        Q 11++[10]) hQ9Split) hFull
  have hQ11Fixed : (Q 11).take 10=B581Q9TwoFiveCut.q11SecondSurvivor := by
    simpa only [q11SurvivorSix,B581Q9TwoFiveCut.q11SecondSurvivor] using hQ11Ten
  have hCut := two_five_same_phase10_cut K (Q 11) hK hH hMap hQ11Fixed
  have hStateFour : Terminal16State (K++[16,16]) 4 :=
    two_five_terminal_state_four K
      (Eq.mp (congrArg (fun W : List Nat =>
        Terminal16State (W++[16,16]) 8) hQ9Split) hTerminal)
  refine ⟨hWhole,
    { earlier := hSurvivor
      q9_prefix := hQ9Ten
      q11_prefix := hQ11Ten
      source_bounded := hK
      image_bounded := hH
      target_bounded := hC
      source_terminal_four := hStateFour
      source_reverse_one := hCut.1
      complete_phase10_tail := hCut.2
      next_steps := ?_ }⟩
  rcases hSurvivor.six_next hQ11Ten with hThree | hSeven
  · obtain ⟨U,hTarget,hTargetState,hPhase12⟩ := hThree
    have hThreeMap :
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 1
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 1) 4=
          (3::U)++[10] :=
      hCut.2.trans (congrArg (fun W : List Nat => W++[10]) hTarget)
    obtain ⟨V,hSource,hV,hVImage,hVReverse,hVState,hVMap⟩ :=
      q9_two_five_three_next K U hK hH hStateFour hCut.1 hThreeMap
    exact Or.inl
      ⟨V,U,hSource,hTarget,hV,hVImage,hVReverse,hVState,hVMap,
        hTargetState,hPhase12⟩
  · obtain ⟨U,hTarget,hTargetState,hPhase12⟩ := hSeven
    have hSevenMap :
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 1
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 1) 4=
          (7::U)++[10] :=
      hCut.2.trans (congrArg (fun W : List Nat => W++[10]) hTarget)
    obtain ⟨V,hSource,hV,hVImage,hVReverse,hVState,hVMap⟩ :=
      q9_two_five_seven_next K U hK hH hStateFour hCut.1 hSevenMap
    exact Or.inr
      ⟨V,U,hSource,hTarget,hV,hVImage,hVReverse,hVState,hVMap,
        hTargetState,hPhase12⟩

theorem closing_b581_row107_q9_two_five_three_head_cases
    (Q : Nat → List Nat) (B U : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ11Ten : (Q 11).take 10=q11SurvivorSix)
    (hQ9Ten : (Q 9).take 10=q9TwoFivePrefix)
    (hTailThree : (Q 11).drop 10=3::U) :
    ClosingOpeningWholeState Q B n ∧ B581Q9TwoFiveData Q B ∧
      ∃ x D, U=x::D ∧
        TwoFiveThreeSurvivingHeadCase
          x (exitCarry D.reverse 1) (((Q 13).drop 10).tail.headD 0) := by
  have hData :=
    (closing_b581_row107_q9_two_five_next
      Q B n hWhole hB9 hC10 hQ11Ten hQ9Ten).2
  obtain ⟨x,D,hU,hCase⟩ :=
    (closing_b581_row107_three_head_cases
      Q B U n hWhole hB9 hC10 hQ11Ten hTailThree).2.2
  have hNotSix : x≠6 := by
    intro hxSix
    have hUSix : U=6::D := by
      simpa only [hxSix] using hU
    rcases hData.next_steps with hThree | hSeven
    · obtain ⟨V,T,hSource,hTarget,hV,hVImage,hVReverse,hVState,hVMap,
        hTargetState,hPhase12⟩ := hThree
      have hUT : U=T := (List.cons.inj (hTailThree.symm.trans hTarget)).2
      have hTSix : T=6::D := hUT.symm.trans hUSix
      have hVMapSix :
          paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
            (1+exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
            (6::D)++[10] :=
        hVMap.trans (congrArg (fun W : List Nat => W++[10]) hTSix)
      have hPhase10Six : AlignedPaddedState V ((6::D)++[10]) 1 1 1 1 4 1 :=
        { source_bounded := hV
          image_bounded := hVImage
          low_bit := by decide
          high_bit := by decide
          reflected_bit := by decide
          source_reverse := hVReverse
          source_reverse_bit := by decide
          scan := ⟨0,
            1+exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1,
            by decide,by omega,hVMapSix⟩ }
      have hSourceStateSix : Terminal16State ((6::D)++[10,13]) 1 :=
        Eq.mp (congrArg (fun W : List Nat =>
          Terminal16State (W++[10,13]) 1) hTSix) hTargetState
      let R := ((Q 13).drop 10).tail
      have hPhase12Six : AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0 :=
        Eq.mp (congrArg (fun W : List Nat =>
          AlignedPaddedState W (R++[4]) 0 1 0 6 2 0) hTSix) hPhase12
      have hR : bounded R := fun z hz => hData.earlier.earlier.source_suffix_bounded z
        (by rw [hData.earlier.earlier.source_nine]; exact List.mem_cons_of_mem 9 hz)
      have hRImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 0) := by
        intro z hz
        apply hData.earlier.earlier.image_suffix_bounded z
        rw [hData.earlier.earlier.source_image_nine]
        exact List.mem_cons_of_mem 9 hz
      exact phase10_state_six_phase12_source_six_row107_impossible V D R
        hVState hPhase10Six hSourceStateSix hPhase12Six hR hRImage
        hData.earlier.earlier.source_terminal_six
        hData.earlier.earlier.source_tail_reverse
        hData.earlier.earlier.image_tail_reverse
    · obtain ⟨V,T,hSource,hTarget,hV,hVImage,hVReverse,hVState,hVMap,
        hTargetState,hPhase12⟩ := hSeven
      have hBad : (3:Nat)=7 := (List.cons.inj (hTailThree.symm.trans hTarget)).1
      omega
  have hRemaining : TwoFiveThreeSurvivingHeadCase
      x (exitCarry D.reverse 1) (((Q 13).drop 10).tail.headD 0) := by
    rcases hCase with hFour | hSix | hEight | hNine
    · exact Or.inl hFour
    · exact False.elim (hNotSix hSix.1)
    · exact Or.inr (Or.inl hEight)
    · exact Or.inr (Or.inr hNine)
  exact ⟨hWhole,hData,x,D,hU,hRemaining⟩

#print axioms closing_b581_row107_q9_two_five_next
#print axioms closing_b581_row107_q9_two_five_three_head_cases
end B581Q9TwoFiveSameWord
end UniformCapLeftTailDynamics
