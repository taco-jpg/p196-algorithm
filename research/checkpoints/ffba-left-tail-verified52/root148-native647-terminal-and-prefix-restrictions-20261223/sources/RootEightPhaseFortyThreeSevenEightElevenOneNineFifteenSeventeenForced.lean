import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate

/-! Necessary same-word phase56/58/60 restrictions in the actual head17 arm.
The exact full terminal16 and terminal10 cuts force the remaining actual
reverse-one carry to1. The entire prior trace and both physical parents
are preserved. This source is uncompiled and does not exclude the whole arm. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

namespace PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced
set_option autoImplicit false
set_option maxHeartbeats 4000000


/-- The phase56 target head is read from the complete same-X cut. -/
theorem phase56_nine_seventeen_head
    (G V B Z A N D X K : List Nat) (n : Nat)
    (hWords : FourteenPhase56Words G V B Z A N D X K n)
    (hn : n=1) (hDhead : D.headD 0=9)
    (hDtail : exitCarry D.tail.reverse 0=1) :
    X.headD 0=9 ∧ K.headD 0=17+exitCarry X.reverse 0 ∧
      exitCarry X.reverse 0≤1 := by
  obtain ⟨hSources,hGword,hVword,hBword,hNdef,hXdef,hA,hN,hD,hX,hK,
    hAr,hnDef,hnBit,hDdef,hKcut,hZword,hDlen,hXlen,hKlen,hDne,hXne,hKne⟩ := hWords
  have hAligned := ffba_seven_even_aligned_head D X 0 0 hDne hXdef
  have hXhead : X.headD 0=9 := by
    simpa only [hDhead,hDtail,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hAligned
  have hu : exitCarry X.reverse 0≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hFirst := ffba_seven_even_padded_head X K 0 0
    (7+n+exitCarry X.reverse 0) (8+exitCarry X 0) 16 hXne hKne hKcut
  have hKhead : K.headD 0=17+exitCarry X.reverse 0 := by
    have hh : 9+(7+1+exitCarry X.reverse 0)=K.headD 0 := by
      simpa only [hXhead,hn,Nat.add_zero,Nat.reduceMod] using hFirst
    omega
  exact ⟨hXhead,hKhead,hu⟩

/-- The high inlet remains1 on the same aligned following word. -/
theorem aligned_seventeen_eighteen_head_bounds
    (K H : List Nat) (hK : bounded K) (hKne : K≠[])
    (hKlo : 17≤K.headD 0) (hKhi : K.headD 0≤18)
    (hHdef : H=N152CarrySeparation.NeutralRunInverse.aligned K 1 1) :
    15≤H.headD 0 ∧ H.headD 0≤18 := by
  have hv := ffba_seven_even_tail_bound K 1 hK (by decide)
  have hkCases : K.headD 0=17 ∨ K.headD 0=18 := by omega
  have hvCases : exitCarry K.tail.reverse 1=0 ∨
      exitCarry K.tail.reverse 1=1 := by omega
  have hHead := ffba_seven_even_aligned_head K H 1 1 hKne hHdef
  rcases hkCases with hk | hk <;> rcases hvCases with hv | hv
  all_goals
    simp only [hk,hv,Nat.reduceAdd,Nat.reduceMod] at hHead
    constructor <;> first | decide | omega

/-- This head is the output of the actual peeled terminal10 map. -/
theorem phase58_fifteen_eighteen_tail_head
    (H T : List Nat) (hHne : H≠[]) (hTne : T≠[])
    (hHlo : 15≤H.headD 0) (hHhi : H.headD 0≤18)
    (hCut : List.zipWith (·+·) (digits H 1++[4+exitCarry H 1])
      (7::(digits H.reverse 1).reverse)=T++[10]) :
    13≤T.headD 0 ∧ T.headD 0≤16 := by
  have hFirst := ffba_seven_even_padded_head H T 1 1
    7 (4+exitCarry H 1) 10 hHne hTne hCut
  have hCases : H.headD 0=15 ∨ H.headD 0=16 ∨
      H.headD 0=17 ∨ H.headD 0=18 := by omega
  rcases hCases with hh | hh | hh | hh
  all_goals
    simp only [hh,Nat.reduceAdd,Nat.reduceMod] at hFirst
    constructor <;> first | decide | omega

/-- The words H and T are exact tails of E and P, with the full residual. -/
def FourteenSeventeenForcedWords
    (G V B Z W R Y C A N D X K E P J L H T : List Nat)
    (n q s : Nat) : Prop :=
  FourteenSeventeenLateWords G V B Z W R Y C A N D X K E P J L n q s ∧
  X.headD 0=9 ∧ K.headD 0=17+exitCarry X.reverse 0 ∧
  exitCarry X.reverse 0≤1 ∧ 17≤K.headD 0 ∧ K.headD 0≤18 ∧
  E=16::H ∧ P=16::T ∧
  H=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 ∧
  H.length=K.length ∧ T.length=H.length ∧
  bounded H ∧ bounded T ∧ H≠[] ∧ T≠[] ∧
  15≤H.headD 0 ∧ H.headD 0≤18 ∧ exitCarry H.reverse 1=1 ∧
  List.zipWith (·+·) (digits H 1++[4+exitCarry H 1])
    (7::(digits H.reverse 1).reverse)=T++[10] ∧
  13≤T.headD 0 ∧ T.headD 0≤16 ∧ exitCarry T.reverse 1=1 ∧
  s=1 ∧ J.headD 0=14 ∧ L.headD 0=6

/-- The same phase56/58 words rule out the remaining scalar value s=0. -/
theorem fourteen_seventeen_forced_sources
    (G V B Z W R Y C A N D X K E P J L : List Nat) (n q s : Nat)
    (hLate : FourteenSeventeenLateWords
      G V B Z W R Y C A N D X K E P J L n q s) :
    ∃ H T : List Nat, FourteenSeventeenForcedWords
      G V B Z W R Y C A N D X K E P J L H T n q s := by
  have hKeep := hLate
  obtain ⟨hParent,hn,hq,hA13,hAtail,hN8,hNr,hD9,hDtail,
    hP16,hJhead,hJr,hLhead,hsDef,hsBit⟩ := hLate
  have hHeads := phase56_nine_seventeen_head
    G V B Z A N D X K n hParent.1.1 hn hD9 hDtail
  obtain ⟨hX9,hKhead,hu⟩ := hHeads
  have hKlo : 17≤K.headD 0 := by omega
  have hKhi : K.headD 0≤18 := by omega
  have h58 := hParent.1
  obtain ⟨h56,hWdef,h58map,hRtail,hEdef,hqDef,hqBit,hE,hP,hEhead,hEr,
    hWword,hRword,hCut58,hPlen,hEne,hPne,hPhead,hPlo,hPhi,hPr⟩ := h58
  obtain ⟨hSources,hGword,hVword,hBword,hNdef,hXdef,hA,hN,hD,hX,hK,
    hAr,hnDef,hnBit,hDdef,hKcut,hZword,hDlen,hXlen,hKlen,hDne,hXne,hKne⟩ := h56
  have hE16 : E.headD 0=16 := by
    simpa only [hn,hq,Nat.reduceMul,Nat.reduceAdd] using hEhead
  obtain ⟨e,H,hEword0⟩ := List.exists_cons_of_ne_nil hEne
  have he : e=16 := by simpa only [hEword0,List.headD_cons] using hE16
  have hEword : E=16::H := by simpa only [he] using hEword0
  obtain ⟨p,T,hPword0⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p=16 := by simpa only [hPword0,List.headD_cons] using hP16
  have hPword : P=16::T := by simpa only [hp] using hPword0
  have hHdef : H=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 := by
    have hh := congrArg (fun U : List Nat => U.tail) hEdef
    simpa only [hEword,hn,Nat.reduceAdd,aligned_cons,List.tail_cons,Nat.reduceDiv]
      using hh
  have hHlen : H.length=K.length := by
    simp only [hHdef,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,digits_length,List.length_reverse,Nat.min_self]
  have hTlen : T.length=H.length := by
    have hh : T.length+1=H.length+1 := by
      simpa only [hPword,hEword,List.length_cons] using hPlen
    exact Nat.add_right_cancel hh
  have hH : bounded H := by
    intro x hx
    exact hE x (by rw [hEword]; exact List.mem_cons_of_mem 16 hx)
  have hT : bounded T := by
    intro x hx
    exact hP x (by rw [hPword]; exact List.mem_cons_of_mem 16 hx)
  have hHne : H≠[] := by
    intro hh
    have hk : K.length=0 := by
      simpa only [hh,List.length_nil] using hHlen.symm
    exact hKne (List.length_eq_zero.mp hk)
  have hTne : T≠[] := by
    intro ht
    have hh : H.length=0 := by
      simpa only [ht,List.length_nil] using hTlen.symm
    exact hHne (List.length_eq_zero.mp hh)
  have hHrange := aligned_seventeen_eighteen_head_bounds K H hK hKne hKlo hKhi hHdef
  have hHtail := ffba_seven_even_tail_bound H 1 hH (by decide)
  have hHr : exitCarry H.reverse 1=1 :=
    (ffba_seven_even_reverse_head H 1 hHne).trans
      (ffba_t9_late_large_reverse_scalar _ _
        (Nat.le_trans (by decide : (10:Nat)≤15) hHrange.1) hHrange.2 hHtail)
  have hTailCut : List.zipWith (·+·) (digits H 1++[4+exitCarry H 1])
      (7::(digits H.reverse 1).reverse)=T++[10] := by
    have hh := hCut58
    change ffba_t9_fourteen_cut_word E 1 1 (4+exitCarry E 1) 9=P++[10] at hh
    rw [hEword,ffba_t9_fourteen_cut_cons,hHr] at hh
    have hCons : 16::(ffba_t9_fourteen_cut_word H 1 1
        (4+exitCarry H 1) 7)=16::(T++[10]) := by
      simpa only [hPword,exitCarry,List.cons_append,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    simpa only [ffba_t9_fourteen_cut_word] using (List.cons.inj hCons).2
  have hTrange := phase58_fifteen_eighteen_tail_head H T hHne hTne hHrange.1 hHrange.2 hTailCut
  have hTtail := ffba_seven_even_tail_bound T 1 hT (by decide)
  have hTr : exitCarry T.reverse 1=1 :=
    (ffba_seven_even_reverse_head T 1 hTne).trans
      (ffba_t9_late_large_reverse_scalar _ _
        (Nat.le_trans (by decide : (10:Nat)≤13) hTrange.1)
        (Nat.le_trans hTrange.2 (by decide : (16:Nat)≤18)) hTtail)
  have hsOne : s=1 := hsDef.trans (by
    simpa only [hPword,List.tail_cons] using hTr)
  have hJ14 : J.headD 0=14 := by simpa only [hsOne,Nat.reduceAdd] using hJhead
  have hL6 : L.headD 0=6 := by simpa only [hsOne,Nat.reduceAdd] using hLhead
  exact ⟨H,T,hKeep,hX9,hKhead,hu,hKlo,hKhi,hEword,hPword,
    hHdef,hHlen,hTlen,hH,hT,hHne,hTne,hHrange.1,hHrange.2,hHr,hTailCut,
    hTrange.1,hTrange.2,hTr,hsOne,hJ14,hL6⟩

/-- Every position is on the same original Q word. -/
def NineFifteenSeventeenForcedFacts (Q : Nat → List Nat) : Prop :=
  17≤(Q 57).tail.tail.tail.tail.headD 0 ∧
  (Q 57).tail.tail.tail.tail.headD 0≤18 ∧
  (Q 58).tail.tail.tail.tail≠[] ∧
  15≤(Q 58).tail.tail.tail.tail.headD 0 ∧
  (Q 58).tail.tail.tail.tail.headD 0≤18 ∧
  (Q 59).tail.tail.tail.tail≠[] ∧
  13≤(Q 59).tail.tail.tail.tail.headD 0 ∧
  (Q 59).tail.tail.tail.tail.headD 0≤16 ∧
  exitCarry (Q 59).tail.tail.tail.tail.reverse 1=1 ∧
  (Q 60).tail.tail.tail.headD 0=14 ∧
  (Q 61).tail.tail.headD 0=6

abbrev NineFifteenSeventeenForcedTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenSeventeenLateTrace Q ∧
    ((Q 57).tail.tail.tail.headD 0=17 →
      ∃ (V B A N D X K E P J L H T : List Nat) (n q s : Nat),
        FourteenSeventeenForcedWords ((Q 53).tail.tail.tail.tail)
          V B (Q 57) (Q 58) (Q 59) (Q 60) (Q 61)
          A N D X K E P J L H T n q s ∧
        NineFifteenSeventeenForcedFacts Q)

/-- The complete prior trace supplies all actual witnesses unchanged. -/
theorem nine_fifteen_seventeen_forced_sources
    (Q : Nat → List Nat) (hPrior : NineFifteenSeventeenLateTrace Q) :
    NineFifteenSeventeenForcedTrace Q := by
  have hKeep := hPrior
  refine ⟨hKeep,?_⟩
  intro h17
  obtain ⟨V,B,A,N,D,X,K,E,P,J,L,n,q,s,hLate,hFacts⟩ := hPrior.2 h17
  obtain ⟨H,T,hForced⟩ := fourteen_seventeen_forced_sources
    ((Q 53).tail.tail.tail.tail) V B (Q 57) (Q 58) (Q 59) (Q 60) (Q 61)
    A N D X K E P J L n q s hLate
  have hForcedKeep := hForced
  obtain ⟨hLateKeep,hX9,hKhead,hu,hKlo,hKhi,hEword,hPword,
    hHdef,hHlen,hTlen,hH,hT,hHne,hTne,hHlo,hHhi,hHr,hTailCut,
    hTlo,hThi,hTr,hsOne,hJ14,hL6⟩ := hForced
  have hParent := hLateKeep.1
  obtain ⟨h58,hYdef,h60,hY,hC,hJdef,hJ,hL,hPf,hYword,hCword,
    hLdef,hJlen,hLlen,hLne⟩ := hParent
  obtain ⟨h56,hWdef,h58map,hRtail,hEdef,hqDef,hqBit,hE,hP,hEhead,hEr,
    hWword,hRword,hCut58,hPlen,hEne,hPne,hPhead,hPlo,hPhi,hPr⟩ := h58
  obtain ⟨hSources,hGword,hVword,hBword,hNdef,hXdef,hA,hN,hD,hX,hK,
    hAr,hnDef,hnBit,hDdef,hKcut,hZword,hDlen,hXlen,hKlen,hDne,hXne,hKne⟩ := h56
  refine ⟨V,B,A,N,D,X,K,E,P,J,L,H,T,n,q,s,hForcedKeep,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hZword,List.tail_cons] using hKlo
  · simpa only [hZword,List.tail_cons] using hKhi
  · simpa only [hWword,hEword,List.tail_cons] using hHne
  · simpa only [hWword,hEword,List.tail_cons] using hHlo
  · simpa only [hWword,hEword,List.tail_cons] using hHhi
  · simpa only [hRword,hPword,List.tail_cons] using hTne
  · simpa only [hRword,hPword,List.tail_cons] using hTlo
  · simpa only [hRword,hPword,List.tail_cons] using hThi
  · simpa only [hRword,hPword,List.tail_cons] using hTr
  · simpa only [hYword,List.tail_cons] using hJ14
  · simpa only [hCword,List.tail_cons] using hL6

/-- The complete predecessor physical output is the literal first conjunct. -/
theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_seventeen_forced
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
      NineFifteenSeventeenForcedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_seventeen_late Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_seventeen_forced_sources Q (hKeep.2 h11 hone ht9 h15)


/-- The complete predecessor physical output is the literal first conjunct. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_seventeen_forced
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
      NineFifteenSeventeenForcedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_seventeen_late Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_seventeen_forced_sources Q (hKeep.2 h11 hone ht9 h15)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.phase56_nine_seventeen_head
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.aligned_seventeen_eighteen_head_bounds
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.phase58_fifteen_eighteen_tail_head
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.fourteen_seventeen_forced_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.nine_fifteen_seventeen_forced_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.returning_phase43_seven_eight_eleven_one_nine_fifteen_seventeen_forced
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced.returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_seventeen_forced

end PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenForced
end UniformCapLeftTailDynamics
