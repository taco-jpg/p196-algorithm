import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSeventeenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

/-! Actual t16/o13 sources with Q39 third10. The high-carry phase44
record and its K10 continuation are reused on the same complete words.
Both entire physical h8 parents are retained. Source-only, uncompiled. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion

open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion


open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

namespace PhaseFortyThreeSevenEightSixteenTenHighSources

/-! The actual t16/o13/third10 parent supplies the generic high-carry
record. The branch-specific physical MiddleTargets hypothesis is absent.
Full terminal10, terminal4 and terminal16 identities remain in the records. -/

theorem sixteen_thirteen_ten_actual_sources
    (Q : Nat → List Nat) (hOnly : SixteenThirteenOnlyTrace Q)
    (h10 : (Q 39).tail.tail.headD 0=10) :
    SixteenThirteenOnlyTrace Q ∧ MiddleThirteenTenSourceTrace Q ∧
      (Q 39).tail.tail.tail.headD 0≠17 := by
  have hNew : SixteenThirteenPhase38Trace Q := hOnly.2.2.1
  have h40 : SevenPhase40Trace Q := hOnly.2.1.2.1
  have hLower : SevenPhase42LowerTrace Q := hOnly.2.1.2.2.2.2
  have h37 : PhaseThirtySevenFortyTerminalTrace Q := hOnly.2.1.2.2.2.1
  have hEarly : SevenSevenEarlierTrace Q := hOnly.1.2.1
  have h44 : SixteenPhase44Trace Q := hOnly.1.2.2
  have h13 : (Q 45).tail.tail.tail.headD 0=13 := hOnly.2.2.2.1
  have hVactualr : exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1=0 :=
    hOnly.2.2.2.2.2.1
  have hNo17 : (Q 39).tail.tail.tail.headD 0≠17 := by
    intro h17
    exact sixteen_thirteen_ten_seventeen_impossible Q hNew h40 hLower
      hEarly h44 h37 h13 h10 h17
  have hselected :
      (Q 40).tail.tail.headD 0=1 ∧ (Q 41).tail.tail.headD 0=6 ∧
      exitCarry (Q 41).tail.tail.tail.reverse 1=0 ∧
      (Q 42).tail.tail.headD 0=12 ∧ (Q 43).tail.tail.headD 0=9 := by
    rcases hNew.2 with hten | heleven
    · exact hten.2
    · exact False.elim ((by decide : (11:Nat)≠10) (heleven.1.symm.trans h10))
  obtain ⟨a,b,c,P39,D40,R41,hAshape,hBshape,hCshape,hP39,hD40,hR41,
    hDword,hP39r,hMap40,hCut40,hRows40⟩ := hNew.1
  have ha : a=10 := by simpa only [hAshape,List.headD_cons] using h10
  have hb : b=1 := by simpa only [hBshape,List.headD_cons] using hselected.1
  have hc : c=6 := by simpa only [hCshape,List.headD_cons] using hselected.2.1
  have hR41r : exitCarry R41.reverse 1=0 := by
    simpa only [hCshape,List.tail_cons] using hselected.2.2.1
  have h40selected : phase40FourteenTail 1 D40=R41++[10] := by
    simpa only [hb] using hCut40
  obtain ⟨A40,B40,C40,hQ39,hAactual,hA40,hA40ne,hA40r,hQ40,
    hB40word,hB40,hB40ne,hRest40⟩ := h40
  have hA40shape : A40=10::P39 :=
    hAactual.trans (by simpa only [ha] using hAshape)
  have hQ39word : Q 39=11::6::10::P39 :=
    hQ39.trans (congrArg (fun A : List Nat => 11::6::A) hA40shape)
  have hB40shape : B40=1::D40 := by
    simpa only [hQ40,List.tail_cons,hb] using hBshape
  have hQ40word : Q 40=2::14::1::D40 :=
    hQ40.trans (congrArg (fun B : List Nat => 2::14::B) hB40shape)
  obtain ⟨C42,N42,L43,hQ41,hCactual,hC42ne,hC42f,hC42r,hN42word,
    hN42,hN42ne,hQ42,hQ43,hL43,hL43ne,hFull42,hCut42,hNC,hLN,hLow,hLowQ⟩ := hLower
  have hC42shape : C42=6::R41 :=
    hCactual.trans (by simpa only [hc] using hCshape)
  have hQ41word : Q 41=10::7::6::R41 :=
    hQ41.trans (congrArg (fun C : List Nat => 10::7::C) hC42shape)
  have hNselected : N42=N152CarrySeparation.NeutralRunInverse.aligned (6::R41) 0 1 := by
    simpa only [hC42shape] using hN42word
  have hLhead : L43.headD 0=9 := by
    simpa only [hQ43,List.tail_cons] using hselected.2.2.2.2
  obtain ⟨LE,ME,WE,NE,ZE,YE,HE,hQ43E,hQ44E,hQ45E,hQ46E,hQ47E,hQ48E,hQ49E,
    hLE,hME,hWE,hNE,hZE,hYE,hHE,hLEne,hMEne,hWEne,hNEne,hZlen,hYlen,hHlen,
    hLEf,hLEr,hWEf,hWEr,hZEf,hZEr,hHEf,hHEr,hMEword,hNEword,hYEword,hRestEarly⟩ :=
    hEarly
  have hLsame : LE=L43 :=
    (List.cons.inj (List.cons.inj (hQ43E.symm.trans hQ43)).2).2
  obtain ⟨M44,A44,P45,hQ44,hQ45,hM44,hA44,hM44shape,hFull44,hCut44⟩ := h44.2 h13
  have hWshape : WE=5::13::5::P45 :=
    (List.cons.inj (List.cons.inj (hQ45E.symm.trans hQ45)).2).2
  have hP45 : bounded P45 := by
    intro x hx
    exact hWE x (by
      rw [hWshape]
      exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem 13
        (List.mem_cons_of_mem 5 hx)))
  have hP45r : exitCarry P45.reverse 1=0 := by
    simpa only [hQ45,List.tail_cons] using hVactualr
  have hP45f : exitCarry P45 0=1 := by
    simpa only [hWshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWEf
  have hP45ne : P45≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,exitCarry] using hP45f
    exact (by decide : (0:Nat)≠1) hh
  have hMsame : ME=M44 :=
    (List.cons.inj (List.cons.inj (hQ44E.symm.trans hQ44)).2).2
  have hMword : M44=N152CarrySeparation.NeutralRunInverse.aligned L43 0 0 := by
    simpa only [hMsame,hLsame] using hMEword
  have hLr : exitCarry L43.reverse 0=1 := by
    simpa only [hLsame] using hLEr
  obtain ⟨K43,hL43shape,hK43,hK43r⟩ :=
    aligned_nine_three_sources L43 M44 A44 hL43 hLhead hLr hMword hM44shape
  have hMexpanded : M44=9::3::N152CarrySeparation.NeutralRunInverse.aligned K43 1 0 := by
    simpa only [hL43shape,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hK43r,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hMword
  have hA44word : A44=N152CarrySeparation.NeutralRunInverse.aligned K43 1 0 :=
    (List.cons.inj (List.cons.inj (hM44shape.symm.trans hMexpanded)).2).2
  have hK43f : exitCarry K43 1=0 := by
    have hf : exitCarry L43 0=0 := by simpa only [hLsame] using hLEf
    simpa only [hL43shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hf
  have h44five : thirteenPhase44Tail A44=(5::P45)++[16] := by
    exact hCut44
  obtain ⟨k,v,R43,E44,hKshape,hAselected,hR43,hE44,hR43ne,hE44word,hR43f,
    hHighRows,h44selected⟩ :=
    phase44_five_high_aligned_sources K43 A44 P45 hK43 hA44 hK43r hK43f
      hA44word h44five
  have hActual : MiddleThirteenTenSourceTrace Q := by
    refine ⟨P39,D40,R41,N42,K43,A44,P45,R43,E44,k,v,
      hQ39word,hQ40word,hQ41word,hQ42,?_,?_,?_,hKshape,hAselected,
      hP39,hD40,hR41,hN42,hK43,hA44,hP45,hR43,hE44,
      hDword,hP39r,h40selected,hNselected,hR41r,?_,
      hK43f,hK43r,hA44word,hE44word,hR43ne,hR43f,
      hP45f,hP45r,hP45ne,hHighRows,h44selected⟩
    · simpa only [hL43shape] using hQ43
    · simpa only [hM44shape] using hQ44
    · exact hQ45
    · simpa only [hL43shape] using hCut42

  exact ⟨hOnly,hActual,hNo17⟩

theorem ten_actual_four_ten_impossible
    (Q : Nat → List Nat) (hSources : MiddleThirteenTenSourceTrace Q)
    (hFour : (Q 41).tail.tail.tail.headD 0=4)
    (hTen : (Q 43).tail.tail.tail.tail.headD 0=10) : False := by
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ := hSources
  have hk : k=10 := by
    simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hTen
  have hRr : exitCarry R.reverse 0=1 := by
    rcases hRows with hten | hfifteen
    · exact hten.2.1
    · exact False.elim ((by decide : (15:Nat)≠10) (hfifteen.1.symm.trans hk))
  have hKten : K=10::R := by simpa only [hk] using hKshape
  have h42ten : phase42AfterFifteen N=(9::11::10::R)++[4] := by
    simpa only [hKten] using h42
  have hXfour : X.headD 0=4 := by
    simpa only [hQ41,List.tail_cons] using hFour
  exact phase40_phase42_four_ten_impossible D X N R hD hX hN hR
    h40 hNword h42ten hXfour hRr


theorem ten_actual_kten_sources
    (Q : Nat → List Nat) (hSources : MiddleThirteenTenSourceTrace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (hNo17 : (Q 39).tail.tail.tail.headD 0≠17)
    (hTen : (Q 43).tail.tail.tail.tail.headD 0=10) :
    MiddleThirteenTenSourceTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q ∧
      MiddleThirteenTenKTenTrace Q := by
  have hSaved := hSources
  have hTerminal := h37
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ :=
      hSources
  have hk : k=10 := by
    simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hTen
  have hSelected : exitCarry R.reverse 0=1 ∧ a=2 := by
    rcases hRows with hKten | hKfifteen
    · exact hKten.2
    · exact False.elim ((by decide : (15:Nat)≠10) (hKfifteen.1.symm.trans hk))
  have hKten : K=10::R := by simpa only [hk] using hKshape
  have hAtwo : A=2::E := by simpa only [hSelected.2] using hAshape
  have h42ten : phase42AfterFifteen N=(9::11::10::R)++[4] := by
    simpa only [hKten] using h42
  have hNotFour : X.headD 0≠4 := by
    intro hx4
    have hQfour : (Q 41).tail.tail.tail.headD 0=4 := by
      simpa only [hQ41,List.tail_cons] using hx4
    exact ten_actual_four_ten_impossible Q hSaved hQfour hTen
  have hPno17 : P.headD 0≠17 := by
    simpa only [hQ39,List.tail_cons] using hNo17
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39)
  obtain ⟨u,b,y,m,V,F,Z,H,hPword,hDfull,hXfull,hNfull,hV,hF,hZ,hH,
    hVr,hFword,hHword,hNewRows,h40cut,h42cut⟩ :=
      phase38_phase40_phase42_kten_sources R38 P D X N R
        hR38 hP hD hX hN h38 hPr hDword h40 hXr hNword h42ten hPno17 hNotFour
  refine ⟨hSaved,hTerminal,R38,u,b,y,m,V,F,Z,H,R,E,S,hQ38,?_,?_,?_,?_,?_,?_,hQ45,
    hR38,hV,hF,hZ,hH,hR,hE,hS,hVr,hFword,hHword,hNewRows,?_,
    h40cut,h42cut,hSelected.1,hRf,hRne,hEword,hSf,hSr,hSne,?_⟩
  · simpa only [hPword] using hQ39
  · simpa only [hDfull] using hQ40
  · simpa only [hXfull] using hQ41
  · simpa only [hNfull] using hQ42
  · simpa only [hKten] using hQ43
  · simpa only [hAtwo] using hQ44
  · simpa only [hPword] using h38
  · simpa only [hSelected.2] using h44


abbrev SixteenTenHighTrace (Q : Nat → List Nat) : Prop :=
  SixteenThirteenOnlyTrace Q ∧ MiddleThirteenTenSourceTrace Q ∧
    (Q 39).tail.tail.tail.headD 0≠17 ∧
    ((Q 43).tail.tail.tail.tail.headD 0=10 ∨
      (Q 43).tail.tail.tail.tail.headD 0=15) ∧
    ((Q 41).tail.tail.tail.headD 0=4 →
      (Q 43).tail.tail.tail.tail.headD 0=15) ∧
    ((Q 43).tail.tail.tail.tail.headD 0=10 →
      MiddleThirteenTenKTenTrace Q)

/-- The generic high-carry record belongs to this actual t16 branch.
The old X4 obstruction and full K10 source theorem use the same suffixes. -/
theorem sixteen_thirteen_ten_high_sources
    (Q : Nat → List Nat) (hOnly : SixteenThirteenOnlyTrace Q)
    (h10 : (Q 39).tail.tail.headD 0=10) : SixteenTenHighTrace Q := by
  obtain ⟨hKeep,hSources,hNo17⟩ := sixteen_thirteen_ten_actual_sources Q hOnly h10
  have h37 : PhaseThirtySevenFortyTerminalTrace Q := hKeep.2.1.2.2.2.1
  have hKcases : (Q 43).tail.tail.tail.tail.headD 0=10 ∨
      (Q 43).tail.tail.tail.tail.headD 0=15 := by
    obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
      hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
      hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ := hSources
    rcases hRows with hten | hfifteen
    · apply Or.inl
      simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hten.1
    · apply Or.inr
      simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hfifteen.1
  refine ⟨hKeep,hSources,hNo17,hKcases,?_,?_⟩
  · intro hFour
    rcases hKcases with hTen | hFifteen
    · exact False.elim (ten_actual_four_ten_impossible Q hSources hFour hTen)
    · exact hFifteen
  · intro hTen
    exact (ten_actual_kten_sources Q hSources h37 hNo17 hTen).2.2

theorem returning_phase43_seven_eight_sixteen_ten_high
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      (Q 39).tail.tail.headD 0=10 → SixteenTenHighTrace Q) := by
  have hKeep := returning_phase43_seven_eight_seventeen_excluded Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h10
  have hOnly : SixteenThirteenOnlyTrace Q := hKeep.1.2 h11 hone h16
  exact sixteen_thirteen_ten_high_sources Q hOnly h10

theorem returning_phase12_two_second9_seven_eight_sixteen_ten_high
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      (Q 39).tail.tail.headD 0=10 → SixteenTenHighTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_seventeen_excluded Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h10
  have hOnly : SixteenThirteenOnlyTrace Q := hKeep.1.2 h11 hone h16
  exact sixteen_thirteen_ten_high_sources Q hOnly h10

end PhaseFortyThreeSevenEightSixteenTenHighSources
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenHighSources.sixteen_thirteen_ten_actual_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenHighSources.ten_actual_four_ten_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenHighSources.ten_actual_kten_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenHighSources.sixteen_thirteen_ten_high_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenHighSources.returning_phase43_seven_eight_sixteen_ten_high
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenTenHighSources.returning_phase12_two_second9_seven_eight_sixteen_ten_high
