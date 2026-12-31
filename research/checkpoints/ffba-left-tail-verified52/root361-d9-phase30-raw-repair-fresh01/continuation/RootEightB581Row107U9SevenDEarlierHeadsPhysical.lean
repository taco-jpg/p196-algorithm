import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDPhaseThirtyThreeZeroPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DSourceNinePhaseThirtyFiveTenCut
import P196.UniformCapLeftTailDynamics.RootEightB581DSourceNinePhaseThirtyTailObstruction
import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyTwoThirtySixHeadCut

/-! The unchanged original D guards force the earlier residual heads
11,7,11-or-12,9-through-12. Existing tau0 and complete phase30 results
are reused. The entire original phase36/38/40 data remain retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9SevenPhaseThirtyCut
open B581Row107U9SevenLateThirtyPhysical B581Row107U9SevenLateThirtyTwoPhysical
open B581Row107U9SevenLateThirtySixPhysical B581Row107U9SevenDEarlierCarryPhysical
open B581Row107U9SevenDPhaseThirtyThreeZeroPhysical
open B581DSourceNinePhaseThirtyFiveTenCut B581DSourceNinePhaseThirtyTailObstruction
open B581DPhaseThirtyTwoThirtySixHeadCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDEarlierHeadsPhysical

private theorem bit_one_of_nonzero (x : Nat) (hx : x≤1) (hn : x≠0) : x=1 := by
  omega

structure U9SevenDEarlierHeadsCutData (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDPhaseThirtyThreeZeroCutData Q
  phase30_source : (Q 29).drop 7=4::(Q 29).drop 8
  phase30_tail_word : (Q 29).drop 8=
    (8+exitCarry ((Q 27).drop 9).reverse 1)::(Q 29).drop 9
  phase30_tail_reverse : exitCarry ((Q 29).drop 8).reverse 1=0
  phase30_tail_image : bounded (aligned ((Q 29).drop 8) 0 1)
  phase30_tail_map : paddedScan (aligned ((Q 29).drop 8) 0 1) 0 0
    (8+exitCarry (aligned ((Q 29).drop 8) 0 1).reverse 0) 2=
      ((Q 31).drop 6).tail
  refined : DPhaseThirtySixHeadData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)

structure U9SevenDEarlierHeadsOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDPhaseThirtyThreeZeroOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenDEarlierHeadsCutData Q
  heads : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 31).drop 6).headD 0=11 ∧
      exitCarry ((Q 31).drop 6).tail.reverse 0=1 ∧
      ((Q 33).drop 6).headD 0=7 ∧
      exitCarry ((Q 33).drop 6).reverse 1=0 ∧
      (((Q 35).drop 6).headD 0=11 ∨ ((Q 35).drop 6).headD 0=12) ∧
      exitCarry ((Q 35).drop 6).reverse 1=1 ∧
      9≤((Q 37).drop 6).headD 0 ∧ ((Q 37).drop 6).headD 0≤12

theorem closing_b581_row107_u9_seven_d_earlier_heads_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDEarlierHeadsOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_d_phase33_zero_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hLate : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenDEarlierHeadsCutData Q := by
    intro X hThree hEleven hPZero hZOne
    let R := (Q 29).drop 7
    let A := (Q 29).drop 8
    let T := (Q 29).drop 9
    let W := (Q 31).drop 6
    let V := (Q 33).drop 6
    let P := (Q 35).drop 6
    let Z := (Q 37).drop 6
    let sigma := exitCarry W.reverse 0
    let tau := exitCarry V.reverse 1
    let s := exitCarry ((Q 27).drop 9).reverse 1
    have hPrior := hOld.2.2.late X hThree hEleven hPZero hZOne
    have hPriorKeep := hPrior
    obtain ⟨hCarry,hTau,hD0,hA0,hWord35,hWord37,hP,hImage36,hZ,
      hPNe,hZNe,hPForward,hPState,hZState,hFrame36,hMap36⟩ := hPrior
    have hSigma : sigma=1 := hCarry.1
    have hTauZero : tau=0 := hTau
    have hThirtySix := hOld.2.2.earlier.earlier.phase36
    have hThirtyTwo := hThirtySix.earlier.earlier
    have hThirty := hThirtyTwo.earlier
    obtain ⟨V0,hWord31,hWord33,hDrop33,hTake33,hW,hImage32,hV,
      hLength32,hVNe,hWNe,hSigmaBound,hImage32Bit,hWState,hVState,
      hFrame32,hMap32,hComplement,hCorrelation⟩ := hThirtyTwo.late X hThree
    have hVCanonical : V0=V := hDrop33.symm
    subst V0
    have hComplementZero : (8+s+exitCarry T.reverse 1)/10=0 := by
      change sigma+(8+s+exitCarry T.reverse 1)/10=1 at hComplement
      have hh : 1+(8+s+exitCarry T.reverse 1)/10=1+0 := by
        simpa only [hSigma,Nat.add_zero] using hComplement
      exact Nat.add_left_cancel hh
    obtain ⟨S,hWord29,hRWord,hR,hRReverse,hImage30,hWord31Old,
      hDrop31Old,hTake31Old,hS,hLength30,hState30,hFrame30,hMap30,
      hQ31Head,hQ31TailReverse,hQ33Head⟩ := hThirty.late X hThree
    have hSCanonical : S=W := hDrop31Old.symm
    have hMap30W : paddedScan (aligned R 0 1) 1 0
        (2+exitCarry (aligned R 0 1).reverse 0) 2=W :=
      hMap30.trans hSCanonical
    have hRWordExact : R=4::(8+s)::T := hRWord
    have hAWord : A=(8+s)::T := by
      have hh := congrArg (fun L : List Nat => L.drop 8)
        (hWord29.trans (congrArg
          (fun L : List Nat => u9SevenPhaseTwentyNineSevenPrefix++L) hRWordExact))
      simpa only [u9SevenPhaseTwentyNineSevenPrefix,List.cons_append,
        List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
    have hRWordFour : R=4::A :=
      hRWordExact.trans (congrArg (fun L : List Nat => 4::L) hAWord.symm)
    have hAReverse : exitCarry A.reverse 1=0 := by
      simpa only [hAWord,List.reverse_cons,exit_append,exitCarry] using hComplementZero

    have hImage30Exact : bounded (aligned (4::A) 0 1) :=
      Eq.mp (congrArg (fun L : List Nat => bounded (aligned L 0 1)) hRWordFour) hImage30
    have hMap30Exact : paddedScan (aligned (4::A) 0 1) 1 0
        (2+exitCarry (aligned (4::A) 0 1).reverse 0) 2=W :=
      Eq.mp (congrArg (fun L : List Nat => paddedScan (aligned L 0 1) 1 0
        (2+exitCarry (aligned L 0 1).reverse 0) 2=W) hRWordFour) hMap30W
    obtain ⟨hImage30Word,hImage30Tail,hImage30Reverse,hWWord,hTail30⟩ :=
      phase30_four_zero_tail_complete A W hAReverse hImage30Exact hMap30Exact
    have hWTail : bounded W.tail := fun x hx => hW x
      (by rw [hWWord]; exact List.mem_cons_of_mem 11 hx)
    have hTailBit : exitCarry W.tail.reverse 0≤1 :=
      exit_bound W.tail.reverse 0 (by decide)
        (fun x hx => hWTail x (List.mem_reverse.mp hx))
    have hTailNonzero : exitCarry W.tail.reverse 0≠0 := by
      intro hZero
      have hSource : exitCarry ((8+s)::T).reverse 1=0 :=
        Eq.mp (congrArg (fun L : List Nat => exitCarry L.reverse 1=0) hAWord) hAReverse
      have hImage : bounded (aligned ((8+s)::T) 0 1) :=
        Eq.mp (congrArg (fun L : List Nat => bounded (aligned L 0 1)) hAWord)
          hImage30Tail
      have hMap : paddedScan (aligned ((8+s)::T) 0 1) 0 0
          (8+exitCarry (aligned ((8+s)::T) 0 1).reverse 0) 2=W.tail :=
        Eq.mp (congrArg (fun L : List Nat => paddedScan (aligned L 0 1) 0 0
          (8+exitCarry (aligned L 0 1).reverse 0) 2=W.tail) hAWord) hTail30
      exact phase30_eight_tail_reverse_zero_impossible T W.tail s
        hSource hImage hZero hMap
    have hTailOne : exitCarry W.tail.reverse 0=1 :=
      bit_one_of_nonzero _ hTailBit hTailNonzero
    obtain ⟨P0,Z0,hWord35Old,hDrop35,hTake35,hWord37Old,hDrop37,hTake37,
      hVBoundOld,hImage34,hPBoundOld,hImage36Old,hZBoundOld,
      hVNeOld,hPNeOld,hZNeOld,hLength34,hLength36,
      hSigmaBoundOld,hTauBound,hRhoBound,hImage34Bit,hImage36Bit,
      hVForward,hPForwardOld,hVStateOld,hPStateOld,hZStateOld,
      hFrame34,hMap34,hFrame36Old,hMap36Old⟩ := hThirtySix.late X hThree
    have hPCanonical : P0=P := hDrop35.symm
    have hZCanonical : Z0=Z := hDrop37.symm
    subst P0
    subst Z0
    have hVStateFour : Terminal16State (V++[16,16]) 4 := by
      change Terminal16State (V++[16,16]) (3+sigma) at hVState
      simpa only [hSigma,Nat.reduceAdd] using hVState
    have hMap32Three : paddedScan (aligned W 0 0) 1 0
        (3+exitCarry (aligned W 0 0).reverse 0) 8=V++[16] := by
      change paddedScan (aligned W 0 0) 1 0
        (2+sigma+exitCarry (aligned W 0 0).reverse 0) 8=V++[16] at hMap32
      simpa only [hSigma,Nat.reduceAdd] using hMap32
    have hMap34Five : paddedScan (aligned V 1 1) 0 1
        (5+exitCarry (aligned V 1 1).reverse 1) 4=P++[10] := by
      change paddedScan (aligned V 1 1) 0 1
        (3+2*sigma+tau+exitCarry (aligned V 1 1).reverse 1) 4=P++[10] at hMap34
      simpa only [hSigma,hTauZero,Nat.reduceMul,Nat.reduceAdd] using hMap34
    have hRefined := phase32_phase34_phase36_eleven_positive_tail_complete
      W V P Z hW hV hP hZ hImage32 hImage34 hImage36 hVNe hPNe hZNe
      hWWord hTailOne hWState hVStateFour hPState hZState
      hMap32Three hMap34Five hMap36
    exact
      { earlier := hPriorKeep
        phase30_source := hRWordFour
        phase30_tail_word := hAWord
        phase30_tail_reverse := hAReverse
        phase30_tail_image := hImage30Tail
        phase30_tail_map := hTail30
        refined := hRefined }

  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      late := hLate
      heads := ?_ }⟩
  intro X hThree hEleven hPZero hZOne
  have hCut := hLate X hThree hEleven hPZero hZOne
  have hHead31 : ((Q 31).drop 6).headD 0=11 := by
    simpa only [List.headD_cons] using
      (congrArg (fun L : List Nat => L.headD 0) hCut.refined.word31)
  have hHead33 : ((Q 33).drop 6).headD 0=7 := by
    simpa only [List.headD_cons] using
      (congrArg (fun L : List Nat => L.headD 0) hCut.refined.word33)
  exact ⟨hHead31,hCut.refined.tail31_reverse,hHead33,hCut.refined.reverse33,
    hCut.refined.head35_cases,hCut.refined.reverse35,hCut.refined.head37_bounds⟩

end B581Row107U9SevenDEarlierHeadsPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDEarlierHeadsPhysical.closing_b581_row107_u9_seven_d_earlier_heads_physical
