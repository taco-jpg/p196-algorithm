import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseThirtyThreeSourcesPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseThirtySixCut

/-! Original D7 phase34/36 attachment through the SAME accepted source row.
The three canonical drop6 tails, their literal terminal states, original
forward exits and independent source/image ports remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseThirtyThreeTwelveSources B581U9SevenPhaseThirtyFourCut
open B581U9SevenPhaseThirtySixCut B581Row107U9SevenPhaseThirtyThreeSourcesPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenLateThirtySixPhysical

def u9SevenPhaseThirtyFivePrefix (sigma tau : Nat) : List Nat :=
  [7,5,2,11,16,10+2*sigma+tau]

def u9SevenPhaseThirtySevenPrefix (sigma tau rho : Nat) : List Nat :=
  [8,6,6,8,8,6+4*sigma+2*tau+rho]

structure U9SevenLateThirtySixOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseThirtyThreeSourcesOriginalData Q B
  physical_trace : PhaseThirtyOneThirtyEightTrace Q
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let W := (Q 31).drop 6
      let sigma := exitCarry W.reverse 0
      let V := (Q 33).drop 6
      let tau := exitCarry V.reverse 1
      ∃ P Z,
        let rho := exitCarry P.reverse 1
        let u := exitCarry (aligned V 1 1).reverse 1
        let w := exitCarry (aligned P 1 1).reverse 0
        let d := 3+2*sigma+tau
        let f := 1+4*sigma+2*tau+rho
        Q 35=u9SevenPhaseThirtyFivePrefix sigma tau++P ∧
        (Q 35).drop 6=P ∧ (Q 35).take 6=u9SevenPhaseThirtyFivePrefix sigma tau ∧
        Q 37=u9SevenPhaseThirtySevenPrefix sigma tau rho++Z ∧
        (Q 37).drop 6=Z ∧
        (Q 37).take 6=u9SevenPhaseThirtySevenPrefix sigma tau rho ∧
        bounded V ∧ bounded (aligned V 1 1) ∧
        bounded P ∧ bounded (aligned P 1 1) ∧ bounded Z ∧
        V≠[] ∧ P≠[] ∧ Z≠[] ∧ P.length=V.length ∧ Z.length=P.length ∧
        sigma≤1 ∧ tau≤1 ∧ rho≤1 ∧ u≤1 ∧ w≤1 ∧
        exitCarry V 1=1 ∧ exitCarry P 1=1 ∧
        Terminal16State (V++[16,16]) (3+sigma) ∧
        Terminal16State (P++[10,13]) d ∧
        Terminal16State (Z++[4,10]) f ∧
        AlignedPaddedState V (P++[10]) 1 1 1 d 4 tau ∧
        paddedScan (aligned V 1 1) 0 1 (d+u) 4=P++[10] ∧
        AlignedPaddedState P (Z++[4]) 1 1 0 f 2 rho ∧
        paddedScan (aligned P 1 1) 0 0 (f+w) 2=Z++[4]

theorem closing_b581_row107_u9_seven_late_thirty_six_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateThirtySixOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase33_sources_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTraceCopy := hOld.2.2.physical_trace
  rcases hTraceCopy with
    ⟨h31,h31Forward,h31Reverse,h32Row,h32,h32Map,h33,h34Row,h33Forward,
      h33Reverse,h34,h34Map,h35,h36Row,h35Forward,h35Reverse,h36,hLater⟩
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hOld.2.2.physical_trace
      late := ?_ }⟩
  intro X hThree
  let W := (Q 31).drop 6
  let sigma := exitCarry W.reverse 0
  let V := (Q 33).drop 6
  let tau := exitCarry V.reverse 1
  obtain ⟨V0,hWord31,hWord33,hDrop33,hTake33,hW,hImage32,hV0,hLength32,
      hV0ne,hWne,hSigma,hImage32Bit,hWState,hV0State,hFrame32,hScan32,
      hComplement,hCorrelation⟩ := hOld.2.2.earlier.late X hThree
  have hVCanonical : V0=V := hDrop33.symm
  have hV : bounded V :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hVCanonical) hV0
  have hVne : V≠[] :=
    Eq.mp (congrArg (fun A : List Nat => A≠[]) hVCanonical) hV0ne
  have hVState : Terminal16State (V++[16,16]) (3+sigma) :=
    Eq.mp (congrArg (fun A : List Nat =>
      Terminal16State (A++[16,16]) (3+sigma)) hVCanonical) hV0State
  obtain ⟨hSourceTrace,K,L,J,Y,hQ33,hDropTwo,hKWord,hK,hKne,hKReverse,
      hKForward,hLWord,hL,hQ34,hZeroRowPort,hQ35,hJ,hJne,hJForward,
      hQ36,hQ37,hY,hYne,hYTailne,hYHead,hYLower,hYUpper,hYReverse,
      hYNine,hMap34,hMap36,hJK,hYJ⟩ := hOld.2.2.late X hThree
  have hLFixed : L=aligned ([10,18,17,11+sigma]++V) 1 1 :=
    hLWord.trans (congrArg (fun A : List Nat => aligned A 1 1) hKWord)
  have hImage34 : bounded (aligned ([10,18,17,11+sigma]++V) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hLFixed) hL
  have hMap34Fixed : phase34AfterFive
      (0::aligned ([10,18,17,11+sigma]++V) 1 1)=(5::J)++[10] :=
    Eq.mp (congrArg (fun A : List Nat =>
      phase34AfterFive (0::A)=(5::J)++[10]) hLFixed) hMap34
  obtain ⟨P,hJWord,hJDrop,hJTake,hP,hG,hPV,hTau,hGBit,hJReverse,
      hVForwardBridge,hPForwardBridge,hPState,hFrame34,hScan34⟩ :=
    phase34_u9_seven_four_cell_complete_cut V J sigma hSigma hV hJ
      hImage34 hMap34Fixed
  let rho := exitCarry P.reverse 1
  have hVForward : exitCarry V 1=1 := by
    have hh : exitCarry K 1=exitCarry V 1 :=
      (congrArg (fun A : List Nat => exitCarry A 1) hKWord).trans hVForwardBridge
    exact hh.symm.trans hKForward
  have hPForward : exitCarry P 1=1 := hPForwardBridge.symm.trans hJForward
  have hMForm : aligned (5::J) 0 1=10::aligned J 0 1 := by
    rw [aligned_cons]
    simp only [hJReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hQ36Ten : Q 36=14::10::aligned J 0 1 := by
    simpa only [hJReverse,Nat.add_zero] using hQ36
  have hQ36M : Q 36=14::aligned (5::J) 0 1 :=
    hQ36Ten.trans (congrArg (fun A : List Nat => 14::A) hMForm.symm)
  have hM : bounded (aligned (5::J) 0 1) := by
    intro a ha
    apply h36 a
    rw [hQ36M]
    exact List.mem_cons_of_mem 14 ha
  have hImage36 : bounded
      (aligned (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned (5::A) 0 1))
      hJWord) hM
  have hMap36Fixed : phase36AfterFourteen
      (aligned (5::(u9SevenPhaseThirtyFiveTailPrefix sigma tau++P)) 0 1)=Y++[4] :=
    Eq.mp (congrArg (fun A : List Nat =>
      phase36AfterFourteen (aligned (5::A) 0 1)=Y++[4]) hJWord) hMap36
  obtain ⟨Z,hYWord,hYDrop,hYTake,hZ,hH,hZP,hRho,hHBit,hZState,hFrame36,hScan36⟩ :=
    phase36_u9_seven_five_cell_complete_cut P Y sigma tau hSigma hTau
      hP hY hImage36 hMap36Fixed
  have hWord35 : Q 35=u9SevenPhaseThirtyFivePrefix sigma tau++P := by
    have hh := hQ35.trans (congrArg (fun A : List Nat => 7::5::A) hJWord)
    simpa only [u9SevenPhaseThirtyFivePrefix,u9SevenPhaseThirtyFiveTailPrefix,
      List.cons_append,List.nil_append] using hh
  have hDrop35 : (Q 35).drop 6=P := by
    have hh := congrArg (fun A : List Nat => A.drop 6) hWord35
    simpa only [u9SevenPhaseThirtyFivePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hTake35 : (Q 35).take 6=u9SevenPhaseThirtyFivePrefix sigma tau := by
    have hh := congrArg (fun A : List Nat => A.take 6) hWord35
    simpa only [u9SevenPhaseThirtyFivePrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hWord37 : Q 37=u9SevenPhaseThirtySevenPrefix sigma tau rho++Z := by
    have hh := hQ37.trans (congrArg (fun A : List Nat => 8::A) hYWord)
    simpa only [u9SevenPhaseThirtySevenPrefix,u9SevenPhaseThirtySevenTailPrefix,
      List.cons_append,List.nil_append] using hh
  have hDrop37 : (Q 37).drop 6=Z := by
    have hh := congrArg (fun A : List Nat => A.drop 6) hWord37
    simpa only [u9SevenPhaseThirtySevenPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hTake37 :
      (Q 37).take 6=u9SevenPhaseThirtySevenPrefix sigma tau rho := by
    have hh := congrArg (fun A : List Nat => A.take 6) hWord37
    simpa only [u9SevenPhaseThirtySevenPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hPne : P≠[] := by
    intro hn
    have hh : V.length=0 := by
      simpa only [hn,List.length_nil] using hPV.symm
    exact hVne (List.length_eq_zero_iff.mp hh)
  have hZne : Z≠[] := by
    intro hn
    have hh : P.length=0 := by
      simpa only [hn,List.length_nil] using hZP.symm
    exact hPne (List.length_eq_zero_iff.mp hh)
  exact ⟨P,Z,hWord35,hDrop35,hTake35,hWord37,hDrop37,hTake37,
    hV,hG,hP,hH,hZ,hVne,hPne,hZne,hPV,hZP,hSigma,hTau,hRho,hGBit,hHBit,
    hVForward,hPForward,hVState,hPState,hZState,hFrame34,hScan34,hFrame36,hScan36⟩

#print axioms closing_b581_row107_u9_seven_late_thirty_six_physical
end B581Row107U9SevenLateThirtySixPhysical
end UniformCapLeftTailDynamics
