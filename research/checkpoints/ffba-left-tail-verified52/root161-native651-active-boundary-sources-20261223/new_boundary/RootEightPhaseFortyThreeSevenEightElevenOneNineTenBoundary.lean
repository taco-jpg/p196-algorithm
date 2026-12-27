import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineTen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineTenBoundarySources

/-! Actual same-Q continuation of NineTenOpeningTrace. Both complete physical
return types are preserved literally before the new boundary.
SOURCE ONLY: original Lean compilation and kernel verification are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteen
open PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
open PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
open PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenLate
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenPortOne
open PhaseFortyThreeSevenEightElevenOneNineFifteenPortOneContinuation
open PhaseFortyThreeSevenEightElevenOneNineFifteenPortOneHeads
open PhaseFortyThreeSevenEightElevenOneNineFifteenPortOneBoundary
open PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate
open PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced
open PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyEight
open PhaseFortyThreeSevenEightElevenOneNineFifteenSixtyOneExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneNineTen
open PhaseFortyThreeSevenEightElevenOneNineTenBoundarySources
namespace PhaseFortyThreeSevenEightElevenOneNineTenBoundary

abbrev NineTenBoundaryTrace (Q : Nat → List Nat) : Prop :=
  ∃ P B L E R : List Nat,
    Q 45=8::9::5::10::P ∧ Q 46=(18::11::1::B)++[14] ∧
    Q 47=16::11::3::L ∧ Q 48=14::3::8::E ∧ Q 49=7::8::11::9::R ∧
    bounded P ∧ bounded B ∧ bounded L ∧ bounded E ∧ bounded R ∧
    P≠[] ∧ R≠[] ∧ exitCarry P 1=1 ∧ exitCarry P.reverse 1=1 ∧
    exitCarry L 0=1 ∧ exitCarry L.reverse 1=1 ∧
    exitCarry R 1=0 ∧ exitCarry R.reverse 0=1 ∧
    B=aligned P 1 1 ∧ E=aligned L 0 1 ∧ NineTenBoundarySources B L E R

theorem eleven_one_nine_ten_boundary
    (Q : Nat → List Nat) (hOpen : NineTenOpeningTrace Q) :
    NineTenOpeningTrace Q ∧ NineTenBoundaryTrace Q := by
  have hKeep : ElevenOneNineJoinedTrace Q := hOpen.1
  have hTen : NinePhase46TenActualRow Q := hOpen.2
  have hEarlier : ElevenOneEarlierSources Q := hKeep.1.2.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨Ri,Di,Ci,Fi,Hi,hQ49,hQ50,hQ51,hQ52,hQ53,hDiword,hFiword,
    hRi,hDi,hCi,hFi,hHi,hRine,hDine,hCine,hFine,hHine,hRif,hRir,
    hCif,hCir,hHif,hHir,hDiRi,hCiDi,hFiCi,hHiFi,hMap50,hTail50,hMap52,hTail52⟩ := hKeep.2.2
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R0,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR0,hOne,hAne,hKne,hDne,hR0ne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hR0f,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hw : w=5 := by simpa only [h45,List.tail_cons,List.headD_cons] using hw5
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hO10 : O.headD 0=10 := by
    simpa only [h45,List.tail_cons] using hTen.1
  obtain ⟨d,E,h48new,hE,hEne,hELen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::E := by
    have hh : 14::3::D=14::3::d::E := by simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hD8 : D.headD 0=8 := by
    simpa only [h48,List.tail_cons] using hTen.2.2.2.2.2
  have hd8 : d=8 := by simpa only [hDshape,List.headD_cons] using hD8
  have hD8shape : D=8::E := by simpa only [hd8] using hDshape
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  obtain ⟨o,P,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho10 : o=10 := by simpa only [hOcons,List.headD_cons] using hO10
  have hOshape : O=10::P := by simpa only [ho10] using hOcons
  have hP : bounded P := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 10 hx
  have hP1 : exitCarry P.reverse 1=1 := by
    simpa only [h45,hOshape,List.tail_cons] using hTen.2.1
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha1 : a=1 := by
    simpa only [h46,hAcons,List.cons_append,List.tail_cons,List.headD_cons] using hTen.2.2.1
  have hAshape : A=1::B := by simpa only [ha1] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 1 hx
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk3 : k=3 := by
    simpa only [h47,hKcons,List.tail_cons,List.headD_cons] using hTen.2.2.2.1
  have hKshape : K=3::L := by simpa only [hk3] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 3 hx
  have hLr : exitCarry L.reverse 1=1 := by
    simpa only [h47,hKshape,List.tail_cons] using hTen.2.2.2.2.1
  have hEword : E=aligned L 0 1 := by
    have hh : D=aligned (3::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 3 L 1 1)
    have hDfull : D=8::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hD8shape.symm.trans hDfull)).2
  have hKmap : K=elevenPhase46Tail A :=
    (List.cons.inj (h46actual.trans (phase46_eleven_complete_factor A hA))).2
  have hLmap : L=onePhase46Tail B := by
    have hh : 3::L=elevenPhase46Tail (1::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_one_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have h48actual : eightElevenPhase48Tail 8 E=(9::Ri)++[4] := by
    simpa only [hd8,hQ49,List.tail_cons] using hCut48
  have hBoundary := phase46_one_phase48_nine_boundary B L E Ri hB hL hE hEne
    hLr hLmap hEword h48actual
  have hBword : B=aligned P 1 1 := by
    have hh : A=aligned (10::P) 0 1 := by simpa only [hOshape] using hAword
    have hs := hh.trans (aligned_cons 10 P 0 1)
    have hAfull : A=1::aligned P 1 1 := by
      simpa only [hP1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hAshape.symm.trans hAfull)).2
  obtain ⟨C,J,F,hL10,hE1,hC,hJ,hF,hJr,hEr0,hFword,hFmap,hBcases⟩ := hBoundary.2.2.2
  have hBne : B≠[] := by
    intro hb
    rcases hBcases with ⟨hB9,_,_⟩ | ⟨hB18,_⟩
    · have hf : ([] : List Nat)=9::C := hb.symm.trans hB9
      cases hf
    · have hf : ([] : List Nat)=18::C := hb.symm.trans hB18
      cases hf
  have hPne : P≠[] := by
    intro hp
    apply hBne
    simpa only [hp,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hBword
  have hPf : exitCarry P 1=1 := by
    simpa only [hOshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOf
  have hLf : exitCarry L 0=1 := by
    simpa only [hKshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  refine ⟨hOpen,P,B,L,E,Ri,?_,?_,?_,?_,hQ49,hP,hB,hL,hE,hRi,
    hPne,hRine,hPf,hP1,hLf,hLr,hRif,hRir,hBword,hEword,hBoundary⟩
  · simpa only [hw,hOshape] using h45
  · simpa only [hn,hAshape] using h46
  · simpa only [hn,hKshape] using h47
  · simpa only [hy,hD8shape] using h48

theorem returning_phase43_seven_eight_eleven_one_nine_ten_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((
  (
  (
(
  (
  (
(
  (
(
(
(
  (
  (((  (  (  (  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenPortOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneContinuationTrace Q ∧
        (Q 61).headD 0=18 ∧ (Q 61).tail.headD 0=9)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneHeadTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneBoundaryTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenForcedTrace Q) 
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSixtyEightTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0≠15)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → NineTenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → NineTenBoundaryTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_ten Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact (eleven_one_nine_ten_boundary Q (hKeep.2 h11 hone ht9)).2

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_ten_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((
  (
  (
(
  (
  (
(
  (
(
(
(
  (
  (((  (  (  (  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenPortOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneContinuationTrace Q ∧
        (Q 61).headD 0=18 ∧ (Q 61).tail.headD 0=9)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneHeadTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPortOneBoundaryTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenLateTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSeventeenForcedTrace Q) 
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenSixtyEightTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0≠15)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → NineTenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → NineTenBoundaryTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_ten Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact (eleven_one_nine_ten_boundary Q (hKeep.2 h11 hone ht9)).2

#print axioms eleven_one_nine_ten_boundary
#print axioms returning_phase43_seven_eight_eleven_one_nine_ten_boundary
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_ten_boundary

end PhaseFortyThreeSevenEightElevenOneNineTenBoundary
end UniformCapLeftTailDynamics
