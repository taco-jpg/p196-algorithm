import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing

/-! A conditional predecessor refinement for the same actual middle o13/t15 words.
The generic earlier producers are reused without a t16 premise. Complete
phase42 and phase44 cuts, both nil borders, and all physical parents remain.
This source is uncompiled and has no native acceptance claim. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor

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

private theorem phase44_five_source_heads (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : a%10+3+(a+r)/10=5) : a=2 ∨ a=11 := by
  by_cases hsmall : a < 10
  · left
    have hamod : a % 10 = a := Nat.mod_eq_of_lt hsmall
    rw [hamod] at h
    have ha2 : a ≤ 2 := by omega
    have har : a + r < 10 := by omega
    have hquot : (a + r) / 10 = 0 := Nat.div_eq_of_lt har
    omega
  · right
    have ha10 : 10 ≤ a := by omega
    have haquot : a / 10 = 1 := by omega
    have harquot : (a + r) / 10 = 1 := by omega
    omega

private theorem aligned_low_five_selection (k r a : Nat)
    (hr : r≤1) (hquot : (k+r)/10=0) (hk : 3≤k)
    (ha : a=(k+1)%10+(k+r)%10) (hset : a=2 ∨ a=11) :
    k=5 ∧ r=0 ∧ a=11 := by
  have hk9 : k≤9 := by omega
  by_cases heq : k=9
  · have hr0 : r=0 := by omega
    have ha9 : a=9 := by omega
    omega
  · have hk8 : k≤8 := by omega
    have hlinear : a=2*k+1+r := by omega
    omega

private theorem one_ne_length_add_two (n : Nat) : (1:Nat)≠n+2 := by
  omega

private theorem three_pad_lower (a b : Nat) : 3≤a+3+b := by
  omega

private theorem eleven_boundary_arithmetic (r : Nat) (hr : r≤1) :
    (11+r)/10=1 ∧ (11+r)%10=1+r := by
  constructor <;> omega

/-- The whole terminal4 equation excludes the empty source border before
the first target coefficient is projected. -/
theorem eleven_phase42_following_head_lower
    (Y K : List Nat) (hKne : K≠[])
    (hcut : elevenFollowingPhase42 Y=K++[4]) : 3≤K.headD 0 := by
  obtain ⟨k,R,hKword⟩ := List.exists_cons_of_ne_nil hKne
  cases Y with
  | nil =>
    have hwhole : elevenFollowingPhase42 []=(k::R)++[4] := by
      simpa only [hKword] using hcut
    have htail : ([] : List Nat)=R++[4] := by
      simpa only [elevenFollowingPhase42,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,List.tail_cons,
        Nat.reduceAdd] using congrArg List.tail hwhole
    have hlen : (0:Nat)=R.length+1 := by
      simpa only [List.length_nil,List.length_append,List.length_cons,Nat.add_zero]
        using congrArg List.length htail
    exact False.elim ((Nat.zero_ne_add_one R.length) hlen)
  | cons y F =>
    have hhead : y%10+3+exitCarry (y::F).reverse 0=k := by
      simpa only [elevenFollowingPhase42,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,hKword,Nat.add_zero,Nat.add_assoc]
        using congrArg (fun X : List Nat => X.headD 0) hcut
    have hlo : 3≤y%10+3+exitCarry (y::F).reverse 0 :=
      three_pad_lower (y%10) (exitCarry (y::F).reverse 0)
    simpa only [hKword,List.headD_cons,hhead] using hlo

/-- This factor retains the actual reflected outlet and both final pads. -/
def thirteenElevenPhase44Tail (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 1++[8+exitCarry E 1])
    ((1+exitCarry E.reverse 0)::(digits E.reverse 0).reverse)

theorem thirteen_phase44_eleven_complete_factor
    (E : List Nat) (hE : bounded E) :
    thirteenPhase44Tail (11::E)=5::thirteenElevenPhase44Tail E := by
  have hr : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hfixed := eleven_boundary_arithmetic (exitCarry E.reverse 0) hr
  have hdiv : (11+exitCarry E.reverse 0)/10=1 := hfixed.1
  have hmod : (11+exitCarry E.reverse 0)%10=1+exitCarry E.reverse 0 := hfixed.2
  unfold thirteenPhase44Tail thirteenElevenPhase44Tail
  rw [ffba_seven_eight_reverse_digits_cons 11 E 0]
  simp only [digits,exitCarry,List.reverse_cons,exit_append,hdiv,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]

/-- The same K is the complete phase42 output and the phase44 aligned source.
The fixed target5 selects its first coefficient5 and the true next inlet0. -/
theorem phase42_phase44_five_following_sources
    (Y K A P : List Nat) (hK : bounded K) (hA : bounded A)
    (hPne : P≠[]) (hKr : exitCarry K.reverse 0=0)
    (hKf : exitCarry K 1=0) (hAword : A=aligned K 1 0)
    (h42 : elevenFollowingPhase42 Y=K++[4])
    (h44 : thirteenPhase44Tail A=(5::P)++[16]) :
    ∃ R E : List Nat,
      K=5::R ∧ A=11::E ∧ bounded R ∧ bounded E ∧ R≠[] ∧
      E=aligned R 0 0 ∧ exitCarry R 0=0 ∧ exitCarry R.reverse 0=0 ∧
      elevenFollowingPhase42 Y=(5::R)++[4] ∧
      thirteenPhase44Tail (11::E)=(5::P)++[16] ∧
      thirteenElevenPhase44Tail E=P++[16] := by
  have hAne : A≠[] := by
    intro hn
    have hh : (11:Nat)=5 := by
      simpa only [hn,thirteenPhase44Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,List.headD_cons,
        Nat.reduceAdd] using congrArg (fun X : List Nat => X.headD 0) h44
    exact (by decide : (11:Nat)≠5) hh
  have hKne : K≠[] := by
    intro hn
    apply hAne
    exact hAword.trans (by rw [hn] <;> rfl)
  obtain ⟨a,A0,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have ha18 : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hA0 : bounded A0 := by
    intro x hx
    exact hA x (by rw [hAshape]; exact List.mem_cons_of_mem a hx)
  have ha0r : exitCarry A0.reverse 0≤1 := exit_bound A0.reverse 0 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have hfirst : a%10+3+(a+exitCarry A0.reverse 0)/10=5 := by
    simpa only [hAshape,thirteenPhase44Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,Nat.add_assoc] using
      congrArg (fun X : List Nat => X.headD 0) h44
  have haSet := phase44_five_source_heads a (exitCarry A0.reverse 0) ha18 ha0r hfirst
  obtain ⟨k,R,hKshape⟩ := List.exists_cons_of_ne_nil hKne
  have hR : bounded R := by
    intro x hx
    exact hK x (by rw [hKshape]; exact List.mem_cons_of_mem k hx)
  have hr : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hquot : (k+exitCarry R.reverse 0)/10=0 := by
    simpa only [hKshape,List.reverse_cons,exit_append,exitCarry] using hKr
  have hk3 : 3≤k := by
    simpa only [hKshape,List.headD_cons] using
      eleven_phase42_following_head_lower Y K hKne h42
  have haFormula : a=(k+1)%10+(k+exitCarry R.reverse 0)%10 := by
    simpa only [hAshape,hKshape,aligned_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hAword
  have hselected := aligned_low_five_selection k (exitCarry R.reverse 0) a
    hr hquot hk3 haFormula haSet
  have hKfive : K=5::R := by simpa only [hselected.1] using hKshape
  let E := aligned R 0 0
  have hAeleven : A=11::E := by
    simpa only [hKfive,aligned_cons,hselected.2.1,E,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hAword
  have hE : bounded E := by
    intro x hx
    exact hA x (by rw [hAeleven]; exact List.mem_cons_of_mem 11 hx)
  have hRf : exitCarry R 0=0 := by
    simpa only [hKfive,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have h44selected : thirteenPhase44Tail (11::E)=(5::P)++[16] := by
    simpa only [hAeleven] using h44
  have hEcut : thirteenElevenPhase44Tail E=P++[16] :=
    (List.cons.inj ((thirteen_phase44_eleven_complete_factor E hE).symm.trans
      h44selected)).2
  have hRne : R≠[] := by
    intro hn
    obtain ⟨p,P0,hPshape⟩ := List.exists_cons_of_ne_nil hPne
    have hlen : (1:Nat)=P0.length+2 := by
      simpa only [E,hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,List.reverse_nil,
        List.zipWith_nil_left,thirteenElevenPhase44Tail,List.nil_append,
        List.zipWith_cons_cons,List.length_cons,List.length_nil,List.length_append,
        hPshape,Nat.reduceAdd,Nat.add_zero,Nat.add_assoc] using
        congrArg List.length hEcut
    exact (one_ne_length_add_two P0.length) hlen
  exact ⟨R,E,hKfive,hAeleven,hR,hE,hRne,rfl,hRf,hselected.2.1,
    by simpa only [hKfive] using h42,h44selected,hEcut⟩

/-- Exact prior target15 producer, retained without dropping any old predicate. -/
abbrev MiddleThirteenFifteenRaw (Q : Nat → List Nat) : Prop :=
  ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
    MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
    (Q 49).tail.tail.tail.headD 0=15

abbrev MiddleThirteenElevenPredecessorTrace (Q : Nat → List Nat) : Prop :=
  ∃ P D R N L M A : List Nat,
    Q 39=11::6::11::P ∧ Q 40=2::14::3::D ∧ Q 41=10::7::8::R ∧
    Q 42=1::15::N ∧ Q 43=6::7::L ∧ Q 44=12::15::M ∧
    ElevenFollowingSources P D R N L M A

abbrev MiddleThirteenElevenFiveTrace (Q : Nat → List Nat) : Prop :=
  ∃ R E P Y : List Nat,
    Q 42=1::15::17::3::Y ∧ Q 43=6::7::14::11::5::R ∧
    Q 44=12::15::9::3::11::E ∧ Q 45=8::9::5::13::5::P ∧
    bounded R ∧ bounded E ∧ bounded P ∧ bounded Y ∧ R≠[] ∧ P≠[] ∧
    E=aligned R 0 0 ∧ exitCarry R 0=0 ∧ exitCarry R.reverse 0=0 ∧
    exitCarry P 0=1 ∧ exitCarry P.reverse 1=0 ∧
    elevenFollowingPhase42 Y=(5::R)++[4] ∧
    thirteenPhase44Tail (11::E)=(5::P)++[16] ∧
    thirteenElevenPhase44Tail E=P++[16]

abbrev MiddleThirteenElevenJoinedTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenFifteenRaw Q ∧ SixteenThirteenPhase38Trace Q ∧
    SevenPhase40Trace Q ∧ SevenPhase42LowerTrace Q ∧
    MiddleThirteenElevenPredecessorTrace Q ∧ MiddleThirteenElevenFiveTrace Q

/-- The early generic producer is joined to the identical phase44 word.
No t16 phase47/48 port or t16 physical wrapper is assumed. -/
theorem middle_thirteen_eleven_predecessor_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenFifteenRaw Q)
    (hNew : SixteenThirteenPhase38Trace Q)
    (h40 : SevenPhase40Trace Q) (hLower : SevenPhase42LowerTrace Q)
    (h11 : (Q 39).tail.tail.headD 0=11) :
    MiddleThirteenElevenJoinedTrace Q := by
  have h40Full := h40
  have hLowerFull := hLower
  have hselected :
      (Q 40).tail.tail.headD 0=3 ∧ (Q 41).tail.tail.headD 0=8 ∧
      exitCarry (Q 41).tail.tail.tail.reverse 1=1 ∧
      (Q 42).tail.tail.headD 0=17 ∧ (Q 43).tail.tail.headD 0=14 := by
    rcases hNew.2 with hten | heleven
    · exact False.elim ((by decide : (10:Nat)≠11) (hten.1.symm.trans h11))
    · exact heleven.2
  obtain ⟨a,b,c,P39,D40,R41,hAshape,hBshape,hCshape,hP39,hD40,hR41,
    hDword,hP39r,hMap40,hCut40,hRows40⟩ := hNew.1
  have ha : a=11 := by simpa only [hAshape,List.headD_cons] using h11
  have hb : b=3 := by simpa only [hBshape,List.headD_cons] using hselected.1
  have hc : c=8 := by simpa only [hCshape,List.headD_cons] using hselected.2.1
  have hR41r : exitCarry R41.reverse 1=1 := by
    simpa only [hCshape,List.tail_cons] using hselected.2.2.1
  have h40selected : phase40FourteenTail 3 D40=R41++[10] := by
    simpa only [hb] using hCut40
  obtain ⟨A40,B40,C40,hQ39,hAactual,hA40,hA40ne,hA40r,hQ40,
    hB40word,hB40,hB40ne,hRest40⟩ := h40
  have hA40shape : A40=11::P39 :=
    hAactual.trans (by simpa only [ha] using hAshape)
  have hQ39word : Q 39=11::6::11::P39 :=
    hQ39.trans (congrArg (fun A : List Nat => 11::6::A) hA40shape)
  have hB40shape : B40=3::D40 := by
    simpa only [hQ40,List.tail_cons,hb] using hBshape
  have hQ40word : Q 40=2::14::3::D40 :=
    hQ40.trans (congrArg (fun B : List Nat => 2::14::B) hB40shape)
  obtain ⟨C42,N42,L43,hQ41,hCactual,hC42ne,hC42f,hC42r,hN42word,
    hN42,hN42ne,hQ42,hQ43,hL43,hL43ne,hFull42,hCut42,hNC,hLN,hLow,hLowQ⟩ := hLower
  have hC42shape : C42=8::R41 :=
    hCactual.trans (by simpa only [hc] using hCshape)
  have hQ41word : Q 41=10::7::8::R41 :=
    hQ41.trans (congrArg (fun C : List Nat => 10::7::C) hC42shape)
  have hNselected : N42=aligned (8::R41) 0 1 := by
    simpa only [hC42shape] using hN42word
  have hLhead : L43.headD 0=14 := by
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
  have hfollowing := eleven_phase40_phase42_following_sources
    P39 D40 R41 N42 L43 M44 A44 hP39 hD40 hR41 hN42 hL43 hP39r hR41r
    hDword h40selected hNselected hCut42 hLhead hMword hM44shape
  have hPredecessor : MiddleThirteenElevenPredecessorTrace Q :=
    ⟨P39,D40,R41,N42,L43,M44,A44,hQ39word,hQ40word,hQ41word,
      hQ42,hQ43,hQ44,hfollowing⟩
  obtain ⟨hP39',hD40',hR41',hN42',hL43',hP39r',hR41r',hDword',
    hCut40',hNselected',hCut42',hMword',hMshape',
    p,d,U39,F40,X41,Y42,K43,hP39shape,hD40shape,hR41shape,hN42shape,hL43shape,
    hU39,hF40,hX41,hY42,hK43,hF40word,hY42word,hA44word,hX41r,hK43r,
    hRows,hCut40Following,hCut42Following⟩ := hfollowing
  have hK43f : exitCarry K43 1=0 := by
    have hf : exitCarry L43 0=0 := by simpa only [hLsame] using hLEf
    simpa only [hL43shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hf
  have h44five : thirteenPhase44Tail A44=(5::P45)++[16] := by
    simpa only [hSfive] using hCut44
  obtain ⟨R43,E44,hKfive,hAeleven,hR43,hE44,hR43ne,hE44word,
    hR43f,hR43r,h42five,h44eleven,h44tail⟩ :=
    phase42_phase44_five_following_sources Y42 K43 A44 P45
      hK43 hA44 hP45ne hK43r hK43f hA44word hCut42Following h44five
  have hFive : MiddleThirteenElevenFiveTrace Q := by
    refine ⟨R43,E44,P45,Y42,?_,?_,?_,?_,hR43,hE44,hP45,hY42,hR43ne,hP45ne,
      hE44word,hR43f,hR43r,hP45f,hP45r,h42five,h44eleven,h44tail⟩
    · simpa only [hN42shape] using hQ42
    · simpa only [hL43shape,hKfive] using hQ43
    · simpa only [hM44shape,hAeleven] using hQ44
    · simpa only [hSfive] using hQ45
  exact ⟨hKeep,hNew,h40Full,hLowerFull,hPredecessor,hFive⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven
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
      MiddleThirteenElevenJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_thirteen_fifteen Q h hsix hp hk7 h8
  have hNo := returning_phase43_seven_seven_no_eight Q h hsix hp hk7
  have h37 := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,hNo,h37,?_⟩
  intro h11 hone hTargets ho h39
  have hRaw : MiddleThirteenFifteenRaw Q := hKeep.2 h11 hone hTargets ho
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    obtain ⟨t,M,A,S,B,L,U,T,hQ44,hQ45,hRest⟩ := hRaw.1.2.1
    simp only [hQ45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hNo.1.1.2 hNo.1.2.1 hNo.2 h37.2 hW5
  exact middle_thirteen_eleven_predecessor_sources Q hRaw hNew.2
    hNo.1.2.1 hNo.1.1.1.1.1.2.1 h39

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven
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
      MiddleThirteenElevenJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_fifteen Q h P hrow12 h9 hk7 h8
  have hNo := returning_phase12_two_second9_seven_seven_no_eight Q h P hrow12 h9 hk7
  have h37 := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,hNo,h37,?_⟩
  intro h11 hone hTargets ho h39
  have hRaw : MiddleThirteenFifteenRaw Q := hKeep.2 h11 hone hTargets ho
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    obtain ⟨t,M,A,S,B,L,U,T,hQ44,hQ45,hRest⟩ := hRaw.1.2.1
    simp only [hQ45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hNo.1.1.2 hNo.1.2.1 hNo.2 h37.2 hW5
  exact middle_thirteen_eleven_predecessor_sources Q hRaw hNew.2
    hNo.1.2.1 hNo.1.1.1.1.1.2.2.1 h39

#print axioms eleven_phase42_following_head_lower
#print axioms thirteen_phase44_eleven_complete_factor
#print axioms phase42_phase44_five_following_sources
#print axioms middle_thirteen_eleven_predecessor_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
end UniformCapLeftTailDynamics
