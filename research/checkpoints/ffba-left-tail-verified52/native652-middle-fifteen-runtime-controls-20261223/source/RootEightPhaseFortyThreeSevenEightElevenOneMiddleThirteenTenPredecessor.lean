import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenSeventeen

/-! Conditional actual Q39-third10 sources for the same middle o13/t15 branch.
The existing generic no17 obstruction is reused without a t16 physical premise.
All actual words, terminal equations and previous physical conclusions remain.
This source is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor

macro "ffba_middle_thirteen_five_source_heads" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor.phase44_five_source_heads))

def HighFiveRows (k r a : Nat) : Prop :=
  (k=10 ∧ r=1 ∧ a=2) ∨ (k=15 ∧ r=0 ∧ a=11)

private theorem high_five_selection (k r a : Nat)
    (hk : k≤18) (hr : r≤1) (hq : (k+r)/10=1)
    (ha : a=(k+1)%10+(k+r)%10) (hset : a=2 ∨ a=11) :
    HighFiveRows k r a := by
  have hk9 : 9≤k := by omega
  by_cases h9 : k=9
  · have hr1 : r=1 := by omega
    have ha0 : a=0 := by omega
    rcases hset with h2 | h11 <;> omega
  · have hk10 : 10≤k := by omega
    have hlinear : a+20=2*k+1+r := by omega
    rcases hset with h2 | h11
    · exact Or.inl ⟨by omega,by omega,h2⟩
    · exact Or.inr ⟨by omega,by omega,h11⟩

private theorem high_five_next_inlet (k r a : Nat)
    (h : HighFiveRows k r a) : (k+1)/10=1 := by
  rcases h with ⟨rfl,hr,ha⟩ | ⟨rfl,hr,ha⟩ <;> decide

/-- The true reverse outlet1 and the full phase44 target5 select two
correlated sources. The actual following low inlet is1 in both rows. -/
theorem phase44_five_high_aligned_sources
    (K A P : List Nat) (hK : bounded K) (hA : bounded A)
    (hKr : exitCarry K.reverse 0=1) (hKf : exitCarry K 1=0)
    (hAword : A=aligned K 1 0)
    (h44 : thirteenPhase44Tail A=(5::P)++[16]) :
    ∃ (k a : Nat) (R E : List Nat),
      K=k::R ∧ A=a::E ∧ bounded R ∧ bounded E ∧
      R≠[] ∧ E=aligned R 1 0 ∧ exitCarry R 1=0 ∧
      HighFiveRows k (exitCarry R.reverse 0) a ∧
      thirteenPhase44Tail (a::E)=(5::P)++[16] := by
  have hKne : K≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,List.reverse_nil,exitCarry] using hKr
    exact (by decide : (0:Nat)≠1) hh
  obtain ⟨k,R,hKshape⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k≤18 := hK k (by rw [hKshape]; exact List.mem_cons_self)
  have hR : bounded R := by
    intro x hx
    exact hK x (by rw [hKshape]; exact List.mem_cons_of_mem k hx)
  have hr : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hquot : (k+exitCarry R.reverse 0)/10=1 := by
    simpa only [hKshape,List.reverse_cons,exit_append,exitCarry] using hKr
  let a := (k+1)%10+(k+exitCarry R.reverse 0)%10
  let E := aligned R ((k+1)/10) 0
  have hAshape : A=a::E := by
    simpa only [hKshape,aligned_cons,a,E] using hAword
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hE : bounded E := by
    intro x hx
    exact hA x (by rw [hAshape]; exact List.mem_cons_of_mem a hx)
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hhead : a%10+3+(a+exitCarry E.reverse 0)/10=5 := by
    simpa only [hAshape,thirteenPhase44Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,Nat.add_assoc] using
      congrArg (fun X : List Nat => X.headD 0) h44
  have hset := ffba_middle_thirteen_five_source_heads a (exitCarry E.reverse 0) ha he hhead
  have hrows : HighFiveRows k (exitCarry R.reverse 0) a :=
    high_five_selection k (exitCarry R.reverse 0) a hk hr hquot rfl hset
  have hi := high_five_next_inlet k (exitCarry R.reverse 0) a hrows
  have hRf : exitCarry R 1=0 := by
    simpa only [hKshape,exitCarry,hi] using hKf
  have hRne : R≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,exitCarry] using hRf
    exact (by decide : (1:Nat)≠0) hh
  have hEword : E=aligned R 1 0 := by
    dsimp only [E]
    rw [hi]
  exact ⟨k,a,R,E,hKshape,hAshape,hR,hE,hRne,hEword,hRf,hrows,
    by simpa only [hAshape] using h44⟩

abbrev MiddleThirteenTenSourceTrace (Q : Nat → List Nat) : Prop :=
  ∃ (P D X N K A S R E : List Nat) (k a : Nat),
    Q 39=11::6::10::P ∧ Q 40=2::14::1::D ∧ Q 41=10::7::6::X ∧
    Q 42=1::15::N ∧ Q 43=6::7::9::11::K ∧
    Q 44=12::15::9::3::A ∧ Q 45=8::9::5::13::5::S ∧
    K=k::R ∧ A=a::E ∧
    bounded P ∧ bounded D ∧ bounded X ∧ bounded N ∧ bounded K ∧
    bounded A ∧ bounded S ∧ bounded R ∧ bounded E ∧
    D=aligned P 1 1 ∧ exitCarry P.reverse 1=1 ∧
    phase40FourteenTail 1 D=X++[10] ∧ N=aligned (6::X) 0 1 ∧
    exitCarry X.reverse 1=0 ∧
    phase42AfterFifteen N=(9::11::K)++[4] ∧
    exitCarry K 1=0 ∧ exitCarry K.reverse 0=1 ∧ A=aligned K 1 0 ∧
    E=aligned R 1 0 ∧ R≠[] ∧ exitCarry R 1=0 ∧
    exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧ S≠[] ∧
    HighFiveRows k (exitCarry R.reverse 0) a ∧
    thirteenPhase44Tail (a::E)=(5::S)++[16]

abbrev MiddleThirteenTenJoinedTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenFifteenRaw Q ∧ SixteenThirteenPhase38Trace Q ∧
    SevenPhase40Trace Q ∧ SevenPhase42LowerTrace Q ∧
    PhaseThirtySevenFortyTerminalTrace Q ∧ MiddleThirteenTenSourceTrace Q ∧
    (Q 39).tail.tail.tail.headD 0≠17

/-- The generic earlier no17 theorem is attached to the same middle words.
The new high-carry phase44 row keeps its own exact preceding and following ports. -/
theorem middle_thirteen_ten_predecessor_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenFifteenRaw Q)
    (hNew : SixteenThirteenPhase38Trace Q)
    (h40 : SevenPhase40Trace Q) (hLower : SevenPhase42LowerTrace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (h10 : (Q 39).tail.tail.headD 0=10) :
    MiddleThirteenTenJoinedTrace Q := by
  have h40Full := h40
  have hLowerFull := hLower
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
  have hNselected : N42=aligned (6::R41) 0 1 := by
    simpa only [hC42shape] using hN42word
  have hLhead : L43.headD 0=9 := by
    simpa only [hQ43,List.tail_cons] using hselected.2.2.2.2
  obtain ⟨LE,ME,WE,NE,ZE,YE,HE,hQ43E,hQ44E,hQ45E,hQ46E,hQ47E,hQ48E,hQ49E,
    hLE,hME,hWE,hNE,hZE,hYE,hHE,hLEne,hMEne,hWEne,hNEne,hZlen,hYlen,hHlen,
    hLEf,hLEr,hWEf,hWEr,hZEf,hZEr,hHEf,hHEr,hMEword,hNEword,hYEword,hRestEarly⟩ :=
    hKeep.1.1.2
  have hLsame : LE=L43 :=
    (List.cons.inj (List.cons.inj (hQ43E.symm.trans hQ43)).2).2
  obtain ⟨t,M44,A44,S45,B46,L47,U48,T49,hQ44,hQ45,hQ46,hQ47,hQ48,hQ49,
    hM44,hA44,hS45,hB46,hL47,hU48,hT49,hS45ne,hB46ne,hL47ne,hU48ne,hT49ne,
    hS45r,hL47r,hU48r,hS45f,hL47f,hT49f,hB46word,hU48word,hM44shape,
    hFull44,hCut44,hMap46,hFactor46,hFull46,hMap48,hFull48,hLength,hRow⟩ :=
    hKeep.1.2.1
  have ht : t=15 := by
    simpa only [hQ49,List.tail_cons,List.headD_cons] using hKeep.2
  have hSselected : S45.headD 0=5 ∧ exitCarry S45.tail.reverse 1=0 := by
    rcases hRow with hfourteen | hfifteen
    · exact False.elim ((by decide : (14:Nat)≠15) (hfourteen.1.symm.trans ht))
    · exact ⟨hfifteen.2.1,hfifteen.2.2.1⟩
  obtain ⟨s,P45,hSshape⟩ := List.exists_cons_of_ne_nil hS45ne
  have hs : s=5 := by simpa only [hSshape,List.headD_cons] using hSselected.1
  have hSfive : S45=5::P45 := by simpa only [hs] using hSshape
  have hP45 : bounded P45 := by
    intro x hx
    exact hS45 x (by rw [hSfive]; exact List.mem_cons_of_mem 5 hx)
  have hP45r : exitCarry P45.reverse 1=0 := by
    simpa only [hSfive,List.tail_cons] using hSselected.2
  have hP45f : exitCarry P45 0=1 := by
    simpa only [hSfive,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hS45f
  have hP45ne : P45≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by simpa only [hn,exitCarry] using hP45f
    exact (by decide : (0:Nat)≠1) hh
  have hMsame : ME=M44 :=
    (List.cons.inj (List.cons.inj (hQ44E.symm.trans hQ44)).2).2
  have hMword : M44=aligned L43 0 0 := by
    simpa only [hMsame,hLsame] using hMEword
  have hLr : exitCarry L43.reverse 0=1 := by
    simpa only [hLsame] using hLEr
  obtain ⟨K43,hL43shape,hK43,hK43r⟩ :=
    aligned_nine_three_sources L43 M44 A44 hL43 hLhead hLr hMword hM44shape
  have hMexpanded : M44=9::3::aligned K43 1 0 := by
    simpa only [hL43shape,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hK43r,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hMword
  have hA44word : A44=aligned K43 1 0 :=
    (List.cons.inj (List.cons.inj (hM44shape.symm.trans hMexpanded)).2).2
  have hK43f : exitCarry K43 1=0 := by
    have hf : exitCarry L43 0=0 := by simpa only [hLsame] using hLEf
    simpa only [hL43shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hf
  have h44five : thirteenPhase44Tail A44=(5::P45)++[16] := by
    simpa only [hSfive] using hCut44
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
    · simpa only [hSfive] using hQ45
    · simpa only [hL43shape] using hCut42
  have hNo17 : (Q 39).tail.tail.tail.headD 0≠17 := by
    intro h17
    have hPhead : P39.headD 0=17 := by
      simpa only [hQ39word,List.tail_cons] using h17
    have hPne : P39≠[] := by
      intro hn
      have hh : (0:Nat)=17 := by simpa only [hn,List.headD_nil] using hPhead
      exact (by decide : (0:Nat)≠17) hh
    obtain ⟨p,U,hPshape⟩ := List.exists_cons_of_ne_nil hPne
    have hp : p=17 := by simpa only [hPshape,List.headD_cons] using hPhead
    have hP17 : P39=17::U := by simpa only [hp] using hPshape
    have hU : bounded U := by
      intro x hx
      exact hP39 x (by rw [hP17]; exact List.mem_cons_of_mem 17 hx)
    have hDselected : D40=aligned (17::U) 1 1 := by
      simpa only [hP17] using hDword
    have hQ39selected : Q 39=11::6::10::17::U := by
      simpa only [hP17] using hQ39word
    obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
      hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
    have h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::17::U :=
      hL39word.symm.trans (hQ39actual.symm.trans hQ39selected)
    exact phase38_phase40_phase42_seventeen_impossible
      R38 U D40 R41 N42 L43 M44 A44 hR38 hU hD40 hR41 hN42 hL43
      h38 hDselected h40selected hNselected hCut42 hLhead hLr hMword hM44shape
  exact ⟨hKeep,hNew,h40Full,hLowerFull,h37,hActual,hNo17⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_ten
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
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10
  have hRaw : MiddleThirteenFifteenRaw Q := hKeep.1.2 h11 hone hTargets ho
  have hNo := hKeep.2.1
  have h37 := hKeep.2.2.1
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    obtain ⟨t,M,A,S,B,L,U,T,hQ44,hQ45,hRest⟩ := hRaw.1.2.1
    simp only [hQ45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hNo.1.1.2 hNo.1.2.1 hNo.2 h37.2 hW5
  exact middle_thirteen_ten_predecessor_sources Q hRaw hNew.2
    hNo.1.2.1 hNo.1.1.1.1.1.2.1 h37.2 h10

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten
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
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=10 →
      MiddleThirteenTenJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho h10
  have hRaw : MiddleThirteenFifteenRaw Q := hKeep.1.2 h11 hone hTargets ho
  have hNo := hKeep.2.1
  have h37 := hKeep.2.2.1
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    obtain ⟨t,M,A,S,B,L,U,T,hQ44,hQ45,hRest⟩ := hRaw.1.2.1
    simp only [hQ45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hNo.1.1.2 hNo.1.2.1 hNo.2 h37.2 hW5
  exact middle_thirteen_ten_predecessor_sources Q hRaw hNew.2
    hNo.1.2.1 hNo.1.1.1.1.1.2.2.1 h37.2 h10

#print axioms phase44_five_high_aligned_sources
#print axioms middle_thirteen_ten_predecessor_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_ten
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_ten
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
end UniformCapLeftTailDynamics
