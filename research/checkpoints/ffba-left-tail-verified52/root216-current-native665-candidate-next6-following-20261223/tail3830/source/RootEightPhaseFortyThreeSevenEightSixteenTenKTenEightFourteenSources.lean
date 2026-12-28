import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenKTenEightFollowingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenKTenEightLateSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightSixteenSevenFollowingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourSixteenSevenNineSources

/-! Same-Q K10/output8 continuation through the complete phase32/34/36/38/40/42
terminal equations. The earlier source9 arm is excluded; source14 and its
same-word suffixes remain. SOURCE_ONLY: author/API/independent/native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenSevenNoEight PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion
open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion
open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseFortyThreeSevenEightSixteenElevenThirteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightForced
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixCommonSources
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseEighteenPrefix PhaseThirtyTwoPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen
open PhaseThirtyThirtyEightFifteenEightExclusion PhaseTwentyEightPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeSources
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeResidual
open PhaseThirtyThirtyEightFifteenThreeExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000



open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
open PhaseFortyThreeSevenEightSixteenLateFifteenExclusion

open PhaseFortyThreeSevenEightSixteenLateTenSources
open PhaseFortyThreeSevenEightSixteenLateTenThirteenExclusion
open PhaseFortyThreeSevenEightSixteenLateTenFourteenExclusion

open PhaseFortyThreeSevenEightSixteenTenHighSources

open PhaseFortyThreeSevenEightSixteenTenOnly
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

open PhaseFortyThreeSevenEightSixteenTenLateSources


open PhaseFortyThreeSevenEightSixteenTenTwelveExclusion
open PhaseThirtySixThirtyEightTenThirteenSources

open PhaseFortyThreeSevenEightSixteenTenKTenEarlierSources
open PhaseThirtyFourThirtySixFourCellSources PhaseThirtyFourThirtySixThreeSevenSources
open PhaseThirtyFiveOnePullback
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion

open PhaseFortyThreeSevenEightSixteenTenKTenPhaseThirtyFourSources
open PhaseThirtyTwoThirtyFourSmallOpeningActual
open PhaseThirtyThreeTwelveCoupledTrace


open PhaseFortyThreeSevenEightSixteenTenKTenSmallPreimageSources
open PhaseThirtyFourThirtyEightElevenEightObstruction


open PhaseFortyThreeSevenEightSixteenTenKTenEightPreimages
open PhaseThirtyTwoThirtyEightNineEightObstruction

open PhaseFortyThreeSevenEightSixteenTenKTenEightSixteenSources
open PhaseThirtyFourThirtyEightSixteenEightSources
open PhaseThirtyFourSixteenSevenAlignedSources
open PhaseThirtyThreeTwelvePreimage


open PhaseFortyThreeSevenEightSixteenTenKTenEightFollowingSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightSixteenTenKTenEightLateSources
open PhaseThirtySixThirtyEightSixteenSevenFollowingSources
open PhaseThirtyTwoThirtyFourSixteenSevenNineSources

namespace PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenSources

abbrev TenKTenEightFourteenActual (Q : Nat → List Nat) : Prop :=
  TenKTenEightFollowingActual Q ∧ MiddleThirteenTenKTenTrace Q ∧
    ∃ u i L B D U W E P V F T K R,
      Q 33=12::9::10::18::17::14::8::E ∧
      Q 34=5::0::2::18::16::9::18::P ∧
      Q 35=7::5::2::11::16::7::9::B ∧
      Q 36=14::10::5::3::13::16::9::U ∧
      Q 37=8::6::6::8::7::11::6::D ∧
      Q 38=(12::12::16::15::2::14::W)++[8] ∧
      Q 39=11::6::10::13::8::7::V ∧
      Q 40=2::14::1::7::17::14::F ∧
      Q 41=10::7::6::8::15::13::T ∧
      Q 42=1::15::12::17::11::8::K ∧
      Q 43=6::7::9::11::10::10::R ∧
      bounded L ∧ bounded B ∧ bounded D ∧ bounded U ∧ bounded W ∧
      bounded E ∧ bounded P ∧ bounded V ∧ bounded F ∧
      bounded T ∧ bounded K ∧ bounded R ∧
      L≠[] ∧ B≠[] ∧ D≠[] ∧ E≠[] ∧ V≠[] ∧ R≠[] ∧
      ((u=1 ∧ i=0) ∨ (u=10 ∧ i=1)) ∧
      exitCarry B 0=1 ∧ exitCarry B.reverse 1=1 ∧
      exitCarry D 0=0 ∧ exitCarry D.reverse 0=1 ∧
      exitCarry U.reverse 0=0 ∧
      exitCarry E 0=1 ∧ exitCarry E.reverse 1=1 ∧
      exitCarry V.reverse 1=0 ∧ exitCarry T.reverse 1=1 ∧
      exitCarry R 1=0 ∧
      U=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      W=N152CarrySeparation.NeutralRunInverse.aligned D 0 0 ∧
      P=N152CarrySeparation.NeutralRunInverse.aligned E 0 1 ∧
      F=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 ∧
      SmallPhase34Actual Q 16 (7::9::B) ∧
      phase32AfterSecond L u i=(10::18::17::14::8::E)++[16] ∧
      phase34AfterCell 18 P=B++[10] ∧
      D++[4]=phase36Scan U 1 9 ∧
      V=phase38Scan W 1 ((14+exitCarry W.reverse 0)%10) ∧
      phase40FourRemainder F 1 ((14+exitCarry F.reverse 1)%10)=T++[10] ∧
      phase42EightTenRemainder K 8=R++[4]

abbrev SixteenTenKTenEightFourteenTrace (Q : Nat → List Nat) : Prop :=
  SixteenTenKTenEightFollowingTrace Q ∧
    ((Q 43).tail.tail.tail.tail.headD 0=10 →
      (Q 39).tail.tail.tail.tail.headD 0=8 →
      TenKTenEightFourteenActual Q)

theorem kten_eight_fourteen_actual
    (Q : Nat → List Nat) (hKeep : SixteenTenKTenEightFollowingTrace Q)
    (h10 : (Q 43).tail.tail.tail.tail.headD 0=10)
    (hu8 : (Q 39).tail.tail.tail.tail.headD 0=8) :
    TenKTenEightFourteenActual Q := by
  have hPrior : TenKTenEightFollowingActual Q := hKeep.2 h10 hu8
  have hPriorFull := hPrior
  have hSixteen : SixteenTenKTenEightSixteenTrace Q := hKeep.1
  have hPreimage : SixteenTenKTenEightPreimageTrace Q := hSixteen.1
  have hSmallKeep : SixteenTenKTenSmallPreimageTrace Q := hPreimage.1
  have hPhase34 : SixteenTenKTenPhase34Trace Q := hSmallKeep.1
  have hEarlier : SixteenTenKTenEarlierTrace Q := hPhase34.1
  have hRefined : SixteenTenKTenRefinedTrace Q := hEarlier.1
  have hLate : SixteenTenLateTrace Q := hRefined.1
  have hTen : SixteenTenOnlyTrace Q := hLate.1
  have hKTen : MiddleThirteenTenKTenTrace Q := hTen.1.2.2.2.2.2 h10
  have hKTenFull := hKTen
  obtain ⟨hCoupled,u0,i0,L0,C,A,Y,Z,V,t,w,A0,J,
    h33,h34,h35,h36,h37,h38,h39,hL0,hC,hA,hY,hZ,hV,hA0,hJ,
    hL0ne,hCne,hAne,hui,hCf,hCr,hAf,hAr,hA0f,hYword,hZword,hJword,
    hAligned,hSmall,h32,h34full,h36full,h38full,hSourceRows⟩ := hPrior
  obtain ⟨R38,u,b,y,m,V0,F0,Z0,H0,R0,E0,S0,
    hQ38,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hR38,hV0,hF0,hZ0,hH0,hR0,hE0,hS0,hV0r,hF0word,hH0word,
    hLateRows,hFull38,hFull40,hFull42,hR0r,hR0f,hR0ne,hE0word,
    hS0f,hS0r,hS0ne,hFull44⟩ := hKTen
  have huEq : u=8 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hu8
  have hVeq : V0=V := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail.tail.tail.tail)
        (hQ39.symm.trans h39)
  have hLateSelected : b=17 ∧ y=15 ∧ exitCarry Z0.reverse 1=1 ∧ m=11 := by
    rcases hLateRows with ⟨hu6,hb13,hy11,hzr0,hm2⟩ |
      ⟨hu8',hb17,hy15,hzr1,hm11⟩
    · omega
    · exact ⟨hb17,hy15,hzr1,hm11⟩
  rcases hLateSelected with ⟨hb17,hy15,hZ0r,hm11⟩
  have hRefinedRows := hRefined.2 h10
  have hR0head : R0.headD 0=10 := by
    rcases hRefinedRows with ⟨hr10,ht0,he1,hp3⟩ | ⟨hr10,ht1,he2,hp4⟩
    · simpa only [hQ43,List.tail_cons,List.headD_cons] using hr10
    · simpa only [hQ43,List.tail_cons,List.headD_cons] using hr10
  obtain ⟨r,R,hR0shape⟩ := List.exists_cons_of_ne_nil hR0ne
  have hr10 : r=10 := by
    simpa only [hR0shape,List.headD_cons] using hR0head
  have hRshape : R0=10::R := by simpa only [hr10] using hR0shape
  have hR : bounded R := fun x hx => hR0 x
    (by rw [hRshape]; exact List.mem_cons_of_mem 10 hx)
  have hRf : exitCarry R 1=0 := by
    simpa only [hRshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hR0f
  have hRne : R≠[] := by
    intro hn
    have hBad : (1:Nat)=0 := by simpa only [hn,exitCarry] using hRf
    exact (by decide : (1:Nat)≠0) hBad
  have hVr : exitCarry V.reverse 1=0 := by simpa only [hVeq] using hV0r
  have hFword : F0=N152CarrySeparation.NeutralRunInverse.aligned V 0 1 := by
    simpa only [hVeq] using hF0word
  have h40 : phase40FourRemainder F0 1
      ((17+exitCarry F0.reverse 1)%10)=Z0++[10] := by
    simpa only [hb17] using hFull40
  have h42 : phase42EightTenRemainder H0 11=(10::R)++[4] := by
    simpa only [hm11,hRshape] using hFull42
  obtain ⟨h40keep,h42keep,v,f,V1,F,T,K,hVshape,hFshape,hZshape,hHshape,
    hV1,hF,hT,hK,hTr,hFword1,hKword,hLateFollowing,h42cut⟩ :=
    phase40_phase42_kten_eight_ten_sources V F0 Z0 H0 R
      hV hF0 hZ0 hH0 hVr hZ0r hFword hH0word h40 h42
  have hVheads : V.headD 0=2 ∨ V.headD 0=7 := by
    rcases hLateFollowing with ⟨hv2,hvr1,hf5,hCut⟩ |
      ⟨hv7,hvr0,hf14,hCut⟩
    · left
      simpa only [hVshape,List.headD_cons] using hv2
    · right
      simpa only [hVshape,List.headD_cons] using hv7
  have hCupper : C.headD 0≤10 := by
    rcases hSourceRows with ⟨ht9,hw0,har1,hCut⟩ |
      ⟨ht14,hw9,har0,hjr1,hCut⟩
    · exact (padded_small_head_upper J C 0 (exitCarry J.reverse 1) hCne
        (by decide) (exit_bound J.reverse 1 (by decide)
          (fun x hx => hJ x (List.mem_reverse.mp hx))) hCut).2
    · exact (padded_small_head_upper J C 1 0 hCne
        (by decide) (by decide) hCut).2
  obtain ⟨h36keep,h38keep,B,D,U,W,hCshape,hAshape,hYshape,hZshape0,
    hB,hD,hU,hW,hBr,hDr,hUr,hUword,hWword,h36cut,hVseven⟩ :=
    phase36_phase38_sixteen_seven_following_sources C Y A Z V
      hC hY hA hZ hCne hAne hCupper hCr hAr hYword hZword
      hVheads h36full h38full
  have hVjoin : (v::V1 : List Nat)=
      7::phase38Scan W 1 ((14+exitCarry W.reverse 0)%10) :=
    hVshape.symm.trans hVseven
  have hv7 : v=7 := (List.cons.inj hVjoin).1
  have h38cut : V1=phase38Scan W 1 ((14+exitCarry W.reverse 0)%10) :=
    (List.cons.inj hVjoin).2
  have hLateSeven : exitCarry V1.reverse 1=0 ∧ f=14 ∧
      phase40FourRemainder F 1 ((14+exitCarry F.reverse 1)%10)=T++[10] := by
    rcases hLateFollowing with ⟨hv2,hvr1,hf5,hCut⟩ |
      ⟨hv7',hvr0,hf14,hCut⟩
    · omega
    · exact ⟨hvr0,hf14,hCut⟩
  rcases hLateSeven with ⟨hV1r,hf14,h40cut⟩
  have hBf : exitCarry B 0=1 := by
    simpa only [hCshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCf
  have hDf : exitCarry D 0=0 := by
    simpa only [hAshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAf
  have hBne : B≠[] := by
    intro hn
    have hBad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
    exact (by decide : (0:Nat)≠1) hBad
  have hDne : D≠[] := by
    intro hn
    have hBad : (0:Nat)=1 := by simpa only [hn,List.reverse_nil,exitCarry] using hDr
    exact (by decide : (0:Nat)≠1) hBad
  have hV1ne : V1≠[] := by
    intro hn
    have hBad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hV1r
    exact (by decide : (1:Nat)≠0) hBad
  rcases hSourceRows with ⟨ht9,hw0,hA0r,hCut⟩ |
    ⟨ht14,hw9,hA0r,hJr,hCut⟩
  · have h32nine : phase32AfterSecond L0 u0 i0=
        (10::18::17::9::A0)++[16] := by
      simpa only [ht9] using h32
    have h34nine : paddedScan J 0 1 (exitCarry J.reverse 1) 4=
        (9::B)++[10] := by
      simpa only [hCshape] using hCut
    exact False.elim (phase32_phase34_seventeen_nine_nine_impossible
      L0 A0 J B u0 i0 hL0 hA0 hJ hui hA0r hJword h32nine h34nine)
  · have h34nine : paddedScan J 1 1 0 4=(9::B)++[10] := by
      simpa only [hCshape] using hCut
    obtain ⟨h34keep,E,P,hA0shape,hJshape,hE,hP,hEr,hPword,h34cut⟩ :=
      phase34_one_low_nine_aligned_sources A0 J B
        hA0 hJ hA0r hJr hJword h34nine
    have hEf : exitCarry E 0=1 := by
      simpa only [hA0shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hA0f
    have hEne : E≠[] := by
      intro hn
      have hBad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hEf
      exact (by decide : (0:Nat)≠1) hBad
    have h33new : Q 33=12::9::10::18::17::14::8::E := by
      simpa only [ht14,hA0shape] using h33
    have h34new : Q 34=5::0::2::18::16::9::18::P := by
      simpa only [hw9,hJshape] using h34
    have h35new : Q 35=7::5::2::11::16::7::9::B := by
      simpa only [hCshape] using h35
    have h36new : Q 36=14::10::5::3::13::16::9::U := by
      simpa only [hYshape] using h36
    have h37new : Q 37=8::6::6::8::7::11::6::D := by
      simpa only [hAshape] using h37
    have h38new : Q 38=(12::12::16::15::2::14::W)++[8] := by
      simpa only [hZshape0] using h38
    have h39new : Q 39=11::6::10::13::8::7::V1 := by
      simpa only [hVshape,hv7] using h39
    have h40new : Q 40=2::14::1::7::17::14::F := by
      simpa only [hb17,hFshape,hf14] using hQ40
    have h41new : Q 41=10::7::6::8::15::13::T := by
      simpa only [hy15,hZshape] using hQ41
    have h42new : Q 42=1::15::12::17::11::8::K := by
      simpa only [hm11,hHshape] using hQ42
    have h43new : Q 43=6::7::9::11::10::10::R := by
      simpa only [hRshape] using hQ43
    have hSmallNew : SmallPhase34Actual Q 16 (7::9::B) := by
      simpa only [hCshape] using hSmall
    have h32new : phase32AfterSecond L0 u0 i0=
        (10::18::17::14::8::E)++[16] := by
      simpa only [ht14,hA0shape] using h32
    exact ⟨hPriorFull,hKTenFull,u0,i0,L0,B,D,U,W,E,P,V1,F,T,K,R,
      h33new,h34new,h35new,h36new,h37new,h38new,h39new,h40new,h41new,h42new,h43new,
      hL0,hB,hD,hU,hW,hE,hP,hV1,hF,hT,hK,hR,
      hL0ne,hBne,hDne,hEne,hV1ne,hRne,hui,hBf,hBr,hDf,hDr,hUr,
      hEf,hEr,hV1r,hTr,hRf,hUword,hWword,hPword,hFword1,hKword,
      hSmallNew,h32new,h34cut,h36cut,h38cut,h40cut,h42cut⟩

theorem returning_sixteen_ten_kten_eight_fourteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hKeep : SixteenTenKTenEightFollowingTrace Q) :
    SixteenTenKTenEightFourteenTrace Q := by
  exact ⟨hKeep,fun h10 hu8 => kten_eight_fourteen_actual Q hKeep h10 hu8⟩

theorem returning_phase43_seven_eight_sixteen_ten_kten_eight_fourteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
    (    (   (
(
(
((((
(
((((  (((((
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
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0≠11)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenOnlyTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenRefinedTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEarlierTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenPhase34Trace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenSmallPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightFollowingTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenTenKTenEightFourteenTrace Q) := by
  have hKeep := PhaseFortyThreeSevenEightSixteenTenKTenEightFollowingSources.returning_phase43_seven_eight_sixteen_ten_kten_eight_following_sources Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact returning_sixteen_ten_kten_eight_fourteen_sources Q h
    (hKeep.2 h11 hone h16)

theorem returning_phase12_two_second9_seven_eight_sixteen_ten_kten_eight_fourteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
    (    (   (
(
(
((((
(
((((  (((((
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
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0≠11)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenOnlyTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenLateTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenRefinedTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEarlierTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenPhase34Trace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenSmallPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightPreimageTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenTenKTenEightFollowingTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenTenKTenEightFourteenTrace Q) := by
  have hKeep := PhaseFortyThreeSevenEightSixteenTenKTenEightFollowingSources.returning_phase12_two_second9_seven_eight_sixteen_ten_kten_eight_following_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact returning_sixteen_ten_kten_eight_fourteen_sources Q h
    (hKeep.2 h11 hone h16)

#print axioms kten_eight_fourteen_actual
#print axioms returning_sixteen_ten_kten_eight_fourteen_sources
#print axioms returning_phase43_seven_eight_sixteen_ten_kten_eight_fourteen_sources
#print axioms returning_phase12_two_second9_seven_eight_sixteen_ten_kten_eight_fourteen_sources

end PhaseFortyThreeSevenEightSixteenTenKTenEightFourteenSources
end UniformCapLeftTailDynamics
