import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroPhaseSixSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroNineCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourC6SeventeenBoundary
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTenTenEighteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourExcessFourZeroEighteenCut

/-! Original H0/U9 composition. The SAME phase6 tail forces18, which
removes the phase4 V18 arm. The V13 arm keeps both complete later maps.
The U4/U6 alternatives and every original caller guard remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107Q9FourThirteenSameWord
open B581PhaseSixC6TwelveElevenNineCut B581Row107ZeroPhaseSixSameWord
open B581Row107ZeroNineCut B581PhaseFourC6SeventeenBoundary
open B581PhaseFourTenTenEighteenExclusion B581PhaseFourExcessFourZeroEighteenCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineSameWord

def ZeroNinePhaseFourCases (C Z : List Nat) : Prop :=
  (∃ D, C=0::4::9::D ∧ Terminal16State D 6 ∧
    AlignedPaddedState D (Z++[10]) 0 1 1 9 4 1 ∧
    exitCarry (aligned D 0 1).reverse 1=0 ∧
    paddedScan (aligned D 0 1) 0 1 9 4=Z++[10]) ∨
  (∃ D, C=0::9::9::D ∧ Terminal16State D 1 ∧
    AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0 ∧
    paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])

structure ZeroNineData (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : ZeroPhaseSixData Q B
  coupled : ∃ S F E J Z C : List Nat,
    Q 7=8::S ∧
    S++[4]=phase8FourThirteenSourcePrefix++(4::11::F) ∧
    (Q 9).drop 10=0::4::5::E ∧
    (Q 11).drop 10=7::9::9::J ∧
    Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++Z ∧
    Q 3=[12,12,10,6,4,10,8,11,13,14]++C ∧
    C6TwelveElevenNineData (13::14::C)
      (11::17::10::10::18::Z) ((Q 7).drop 11) ∧
    Terminal16State (Z++[10,13]) 9 ∧
    AlignedPaddedState Z F 1 1 0 9 2 1 ∧
    paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F ∧
    Terminal16State (F++[10]) 9 ∧
    AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1 ∧
    paddedScan (aligned F 1 0) 0 0
      (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]) ∧
    Terminal16State (E++[16,16]) 2 ∧
    AlignedPaddedState E (J++[10]) 0 1 1 1 4 0 ∧
    paddedScan (aligned E 0 1) 1 1
      (exitCarry (aligned E 0 1).reverse 1) 4=J++[10] ∧
    exitCarry J.reverse 1=0 ∧
    (F.headD 0=10 ∨ F.headD 0=15) ∧
    Terminal16State ((9::9::J)++[10,13]) 1 ∧
    AlignedPaddedState (9::9::J) (((Q 13).drop 10).tail++[4]) 0 1 0 6 2 0 ∧
    Terminal16State (14::C) 4 ∧
    AlignedPaddedState C (10::10::18::(Z++[10])) 1 1 1 9 4 0 ∧
    exitCarry (aligned C 1 1).reverse 1=0 ∧
    paddedScan (aligned C 1 1) 0 1 9 4=10::10::18::(Z++[10]) ∧
    ZeroNinePhaseFourCases C Z

theorem closing_b581_row107_zero_nine_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      ((∃ U : List Nat, (Q 11).drop 10=7::U ∧
        (U.headD 0=4 ∨ U.headD 0=6)) ∨ ZeroNineData Q B) := by
  have hJoined := closing_b581_row107_zero_phase_six_data
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBase := hJoined.2
  obtain ⟨S,T,A,U,Y,V,hSeven,hSource,hExtended,hQ9,hQ11,hQ5,hQ3,hC6,
      hYState,hYMap,hYScan,hTState,hTMap,hTScan,hAState,hAMap,hAScan,
      hUState,hUMap,hUHeads,hTHeads⟩ := hBase.coupled
  rcases hUHeads with hUFour | hUSix | hUNine
  · exact ⟨hWhole,hBase,Or.inl ⟨U,hQ11,Or.inl hUFour⟩⟩
  · exact ⟨hWhole,hBase,Or.inl ⟨U,hQ11,Or.inr hUSix⟩⟩
  · cases U with
    | nil =>
      change (0 : Nat)=9 at hUNine
      omega
    | cons u D =>
      have huNine : u=9 := by simpa only [List.headD_cons] using hUNine
      have hDReverse : exitCarry D.reverse 1=0 := by
        have hh : (9+exitCarry D.reverse 1)/10=0 := by
          simpa only [huNine,List.reverse_cons,exit_append,exitCarry]
            using hUMap.source_reverse
        omega
      obtain ⟨F,E,J,hTEleven,hAFourFive,hDNine,hFState,hFMap,hFScan,
          hEState,hEMap,hEScan,hJReverse,hFHeads⟩ :=
        phase8_phase10_zero_nine_complete_cut T A D
          hTState hTMap hTScan hAState
          (by simpa only [huNine,List.cons_append] using hAMap)
          (by simpa only [huNine,List.cons_append] using hAScan)
          hDReverse
      obtain ⟨Z,hYEighteen,hZState,hZMap,hZScan⟩ :=
        phase6_terminal_nine_target_eleven_ten_fifteen_cut Y F hYState
          (by simpa only [hTEleven] using hYMap)
          (by simpa only [hTEleven] using hYScan) hFHeads
      obtain ⟨P,a,W,s,k,hKWord,hPState,hPMap,hPScan,hVWord,hPhase4,
          hWState,hWMap,hWScan⟩ := hC6.1
      have hPWord : P=17::10::10::18::Z := by
        have hh := (List.cons.inj hKWord).2
        simpa only [hYEighteen] using hh.symm
      rcases hPhase4 with hThirteen | hEighteen
      · have hWStateFour : Terminal16State W 4 := by
          simpa only [hThirteen.1,Nat.reduceSub] using hWState
        have hWMapSeventeen :
            AlignedPaddedState W (17::((10::10::18::Z)++[10])) 1 1 1 8 4 1 := by
          simpa only [hPWord,hThirteen.2.1,List.cons_append] using hWMap
        obtain ⟨C,hWFourteen,hCLiteral,hCMap,hCImageZero,hCScan⟩ :=
          phase4_terminal_four_seventeen_boundary W (10::10::18::Z)
            hWStateFour hWMapSeventeen
        have hCMapExact :
            AlignedPaddedState C (10::10::18::(Z++[10])) 1 1 1 9 4 0 := by
          simpa only [List.cons_append] using hCMap
        have hCScanExact : paddedScan (aligned C 1 1) 0 1 9 4=
            10::10::18::(Z++[10]) := by
          simpa only [List.cons_append] using hCScan
        have hCases : ZeroNinePhaseFourCases C Z :=
          phase4_excess_four_zero_ten_eighteen_complete_cut C Z
            hCLiteral hCMapExact hCImageZero hCScanExact
        have hQ5Final : Q 5=[7,12,7,5,3,10,9,12,11,17,10,10,18]++Z := by
          simpa only [hYEighteen,List.cons_append,List.nil_append] using hQ5
        have hQ3Final : Q 3=[12,12,10,6,4,10,8,11,13,14]++C := by
          simpa only [hVWord,hThirteen.1,hWFourteen,
            List.cons_append,List.nil_append] using hQ3
        have hC6Final : C6TwelveElevenNineData (13::14::C)
            (11::17::10::10::18::Z) ((Q 7).drop 11) := by
          simpa only [hVWord,hThirteen.1,hWFourteen,hYEighteen] using hC6
        refine ⟨hWhole,hBase,Or.inr { earlier := hBase, coupled := ?_ }⟩
        exact ⟨S,F,E,J,Z,C,hSeven,
          by simpa only [hTEleven] using hSource,
          by simpa only [hAFourFive] using hQ9,
          by simpa only [huNine,hDNine] using hQ11,
          hQ5Final,hQ3Final,hC6Final,hZState,hZMap,hZScan,
          hFState,hFMap,hFScan,hEState,hEMap,hEScan,hJReverse,hFHeads,
          by simpa only [huNine,hDNine] using hUState,
          by simpa only [huNine,hDNine] using hUMap,
          hCLiteral,hCMapExact,hCImageZero,hCScanExact,hCases⟩
      · have hWStateNine : Terminal16State W 9 := by
          simpa only [hEighteen.1,Nat.reduceSub] using hWState
        have hWMapSeventeen :
            AlignedPaddedState W (17::((10::10::18::Z)++[10])) 1 1 1 8 4 0 := by
          simpa only [hPWord,hEighteen.2.1,List.cons_append] using hWMap
        have hWScanSeventeen : paddedScan (aligned W 1 1) 1 1
            (7+exitCarry (aligned W 1 1).reverse 1) 4=
            17::((10::10::18::Z)++[10]) := by
          simpa only [hPWord,hEighteen.2.2,Nat.reduceSub,List.cons_append]
            using hWScan
        obtain ⟨C,hWEight,hCLiteral,hCState,hCMap,hCScan⟩ :=
          phase4_terminal_nine_seventeen_boundary W (10::10::18::Z)
            hWStateNine hWMapSeventeen hWScanSeventeen
        exact False.elim (phase4_terminal_ten_ten_ten_eighteen_impossible C Z
          hCState (by simpa only [List.cons_append] using hCMap)
          (by simpa only [List.cons_append] using hCScan))

#print axioms closing_b581_row107_zero_nine_cases
end B581Row107ZeroNineSameWord
end UniformCapLeftTailDynamics
