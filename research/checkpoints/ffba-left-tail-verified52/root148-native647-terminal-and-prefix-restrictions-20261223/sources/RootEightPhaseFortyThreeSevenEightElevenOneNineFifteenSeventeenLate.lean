import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenPortOneBoundary

/-! Necessary same-word phase58/60 restrictions in the actual phase57 head17 arm.
The complete Boundary and Continuation predicates remain explicit.
This source has not been compiled and does not exclude the entire arm. -/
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
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The actual upper bound removes exactly the two head18 alternatives. -/
theorem fourteen_reflected_one_bounded_opening
    (G V B Z A N D X K : List Nat) (n : Nat)
    (hWords : FourteenPhase56Words G V B Z A N D X K n)
    (hn : n=1) (hUpper : G.tail.headD 0≤17) :
    FourteenPhase56Words G V B Z A N D X K n ∧
      A.headD 0=13 ∧ exitCarry A.tail.reverse 1=1 ∧
      N.headD 0=8 ∧ exitCarry N.reverse 0=0 ∧
      D.headD 0=9 ∧ exitCarry D.tail.reverse 0=1 := by
  have hKeep := hWords
  have hGword : G=14::A := hWords.2.1
  have hAhead : A.headD 0≤17 := by
    simpa only [hGword,List.tail_cons] using hUpper
  have hRows := (fourteen_reflected_one_opening G V B Z A N D X K n hWords hn).2
  rcases hRows with h13 | h18 | h18
  · exact ⟨hKeep,h13⟩
  · have hBad : (18:Nat)≤17 := by simpa only [h18.1] using hAhead
    exact False.elim ((by decide : ¬((18:Nat)≤17)) hBad)
  · have hBad : (18:Nat)≤17 := by simpa only [h18.1] using hAhead
    exact False.elim ((by decide : ¬((18:Nat)≤17)) hBad)

/-- The full phase60 residual at a leading16 source retains the actual
following reverse-one carry and the true low1/high0 residual inlets. -/
theorem phase60_sixteen_following_opening
    (P J L : List Nat) (hP : bounded P) (hJ : bounded J)
    (hPne : P≠[]) (hJlen : J.length=P.length)
    (hPhead : P.headD 0=16)
    (hJdef : J=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hLdef : L=List.zipWith (·+·) (digits J 1++[2+exitCarry J 1])
      (exitCarry J.reverse 0::(digits J.reverse 0).reverse)) :
    exitCarry P.tail.reverse 1≤1 ∧
      J.headD 0=13+exitCarry P.tail.reverse 1 ∧
      exitCarry J.reverse 0=1 ∧
      L.headD 0=5+exitCarry P.tail.reverse 1 := by
  have hs : exitCarry P.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound P 1 hP (by decide)
  have hsCases : exitCarry P.tail.reverse 1=0 ∨
      exitCarry P.tail.reverse 1=1 := by omega
  have hAligned := ffba_seven_even_aligned_head P J 1 1 hPne hJdef
  have hJhead : J.headD 0=13+exitCarry P.tail.reverse 1 := by
    rcases hsCases with hzero | hone
    · simpa only [hPhead,hzero,Nat.reduceAdd,Nat.reduceMod] using hAligned
    · simpa only [hPhead,hone,Nat.reduceAdd,Nat.reduceMod] using hAligned
  have hJne : J≠[] := by
    intro hj
    have hp : P.length=0 := by
      simpa only [hj,List.length_nil] using hJlen.symm
    exact hPne (List.length_eq_zero.mp hp)
  have hJlo : 10≤J.headD 0 := by omega
  have hJhi : J.headD 0≤18 := by omega
  have ht : exitCarry J.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound J 0 hJ (by decide)
  have hJr : exitCarry J.reverse 0=1 :=
    (ffba_seven_even_reverse_head J 0 hJne).trans
      (ffba_t9_late_large_reverse_scalar _ _ hJlo hJhi ht)
  obtain ⟨j,U,hJword⟩ := List.exists_cons_of_ne_nil hJne
  have hLhead : L.headD 0=(J.headD 0+1)%10+exitCarry J.reverse 0 := by
    rw [hLdef,hJword] <;> rfl
  have hLlast : L.headD 0=5+exitCarry P.tail.reverse 1 := by
    rcases hsCases with hzero | hone
    · simpa only [hJhead,hJr,hzero,Nat.reduceAdd,Nat.reduceMod] using hLhead
    · simpa only [hJhead,hJr,hone,Nat.reduceAdd,Nat.reduceMod] using hLhead
  exact ⟨hs,hJhead,hJr,hLlast⟩

/-- Complete phase60 words with the correlated surviving head and carry row. -/
def FourteenSeventeenLateWords
    (G V B Z W R Y C A N D X K E P J L : List Nat) (n q s : Nat) : Prop :=
  FourteenPhase60Words G V B Z W R Y C A N D X K E P J L n q ∧
  n=1 ∧ q=1 ∧
  A.headD 0=13 ∧ exitCarry A.tail.reverse 1=1 ∧
  N.headD 0=8 ∧ exitCarry N.reverse 0=0 ∧
  D.headD 0=9 ∧ exitCarry D.tail.reverse 0=1 ∧
  P.headD 0=16 ∧
  J.headD 0=13+s ∧ exitCarry J.reverse 0=1 ∧ L.headD 0=5+s ∧
  s=exitCarry P.tail.reverse 1 ∧ s≤1

/-- No phase58 or phase60 map is replaced by an independent scalar row. -/
theorem fourteen_seventeen_late_sources
    (G V B Z W R Y C A N D X K E P J L : List Nat) (n q : Nat)
    (hWords : FourteenPhase60Words G V B Z W R Y C A N D X K E P J L n q)
    (hn : n=1) (hq : q=1) (hUpper : G.tail.headD 0≤17) :
    ∃ s : Nat, FourteenSeventeenLateWords
      G V B Z W R Y C A N D X K E P J L n q s := by
  have hKeep := hWords
  have hOpening := (fourteen_reflected_one_bounded_opening
    G V B Z A N D X K n hWords.1.1 hn hUpper).2
  obtain ⟨h58,hYdef,h60,hY,hC,hJdef,hJ,hL,hPf,hYword,hCword,
    hLdef,hJlen,hLlen,hLne⟩ := hWords
  obtain ⟨h56,hWdef,h58map,hRtail,hEdef,hqDef,hqBit,hE,hP,hEhead,hEr,
    hWword,hRword,hCut58,hPlen,hEne,hPne,hPhead,hPlo,hPhi,hPr⟩ := h58
  have hP16 : P.headD 0=16 := by
    calc
      P.headD 0=E.headD 0 := hPhead
      _=16 := by simpa only [hn,hq,Nat.reduceMul,Nat.reduceAdd] using hEhead
  have hLate := phase60_sixteen_following_opening P J L hP hJ hPne
    hJlen hP16 hJdef hLdef
  obtain ⟨hAhead,hAtail,hNhead,hNr,hDhead,hDtail⟩ := hOpening
  exact ⟨exitCarry P.tail.reverse 1,hKeep,hn,hq,
    hAhead,hAtail,hNhead,hNr,hDhead,hDtail,hP16,
    hLate.2.1,hLate.2.2.1,hLate.2.2.2,rfl,hLate.1⟩

/-- These are correlated positions of the same original words, not new ports. -/
def NineFifteenSeventeenLateFacts (Q : Nat → List Nat) (s : Nat) : Prop :=
  (Q 53).tail.tail.tail.tail.tail.headD 0=13 ∧
  exitCarry (Q 53).tail.tail.tail.tail.tail.tail.reverse 1=1 ∧
  (Q 59).tail.tail.tail.headD 0=16 ∧
  s=exitCarry (Q 59).tail.tail.tail.tail.reverse 1 ∧ s≤1 ∧
  (Q 60).tail.tail.tail.headD 0=13+s ∧
  exitCarry (Q 60).tail.tail.tail.reverse 0=1 ∧
  (Q 61).tail.tail.headD 0=5+s ∧
  ((Q 61).tail.tail.headD 0=5 ∨ (Q 61).tail.tail.headD 0=6)

abbrev NineFifteenSeventeenLateTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenPortOneBoundaryTrace Q ∧
    ((Q 57).tail.tail.tail.headD 0=17 →
      ∃ (V B A N D X K E P J L : List Nat) (n q s : Nat),
        FourteenSeventeenLateWords ((Q 53).tail.tail.tail.tail)
          V B (Q 57) (Q 58) (Q 59) (Q 60) (Q 61)
          A N D X K E P J L n q s ∧
        NineFifteenSeventeenLateFacts Q s)

/-- Boundary selects q=1 on the same K. The complete phase58/60 records
then fix the actual later positions, preserving the entire Boundary parent. -/
theorem nine_fifteen_seventeen_late_sources
    (Q : Nat → List Nat) (hBoundary : NineFifteenPortOneBoundaryTrace Q) :
    NineFifteenSeventeenLateTrace Q := by
  have hKeep := hBoundary
  refine ⟨hKeep,?_⟩
  intro h17
  obtain ⟨V,B,A,N,D,X,K,E,P,J,L,n,q,hWords⟩ := hBoundary.1.1.2
  have hWordsKeep := hWords
  obtain ⟨h58,hYdef,h60,hY,hC,hJdef,hJ,hL,hPf,hYword,hCword,
    hLdef,hJlen,hLlen,hLne⟩ := hWords
  obtain ⟨h56,hWdef,h58map,hRtail,hEdef,hqDef,hqBit,hE,hP,hEhead,hEr,
    hWword,hRword,hCut58,hPlen,hEne,hPne,hPhead,hPlo,hPhi,hPr⟩ := h58
  obtain ⟨hSources,hGword,hVword,hBword,hNdef,hXdef,hA,hN,hD,hX,hK,
    hAr,hnDef,hnBit,hDdef,hKcut,hZword,hDlen,hXlen,hKlen,hDne,hXne,hKne⟩ := h56
  have hn : n=1 := by
    have hh : 16+n=17 := by
      simpa only [hZword,List.tail_cons,List.headD_cons] using h17
    omega
  have hKr : exitCarry K.reverse 1=1 := by
    simpa only [hZword,List.tail_cons] using hBoundary.2.2 h17
  have hq : q=1 := hqDef.trans hKr
  have hUpper : ((Q 53).tail.tail.tail.tail).tail.headD 0≤17 := hBoundary.2.1
  obtain ⟨s,hRows⟩ := fourteen_seventeen_late_sources
    ((Q 53).tail.tail.tail.tail) V B (Q 57) (Q 58) (Q 59) (Q 60) (Q 61)
    A N D X K E P J L n q hWordsKeep hn hq hUpper
  have hRowsKeep := hRows
  obtain ⟨hParent,hnOne,hqOne,hA13,hAtail,hN8,hNr,hD9,hDtail,
    hP16,hJhead,hJr,hLhead,hsDef,hsBit⟩ := hRows
  have hLcases : L.headD 0=5 ∨ L.headD 0=6 := by
    have hCases : s=0 ∨ s=1 := by omega
    rcases hCases with hz | ho
    · exact Or.inl (by simpa only [hz,Nat.reduceAdd] using hLhead)
    · exact Or.inr (by simpa only [ho,Nat.reduceAdd] using hLhead)
  refine ⟨V,B,A,N,D,X,K,E,P,J,L,n,q,s,hRowsKeep,?_⟩
  refine ⟨?_,?_,?_,?_,hsBit,?_,?_,?_,?_⟩
  · simpa only [hGword,List.tail_cons] using hA13
  · simpa only [hGword,List.tail_cons] using hAtail
  · simpa only [hRword,List.tail_cons] using hP16
  · simpa only [hRword,List.tail_cons] using hsDef
  · simpa only [hYword,List.tail_cons] using hJhead
  · simpa only [hYword,List.tail_cons] using hJr
  · simpa only [hCword,List.tail_cons] using hLhead
  · simpa only [hCword,List.tail_cons] using hLcases

/-- The entire predecessor physical return is retained literally. -/
theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_seventeen_late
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
      NineFifteenSeventeenLateTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_port_one_boundary Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_seventeen_late_sources Q (hKeep.2 h11 hone ht9 h15)

/-- The entire predecessor physical return is retained literally. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_seventeen_late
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
      NineFifteenSeventeenLateTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_port_one_boundary Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_seventeen_late_sources Q (hKeep.2 h11 hone ht9 h15)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate.fourteen_reflected_one_bounded_opening
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate.phase60_sixteen_following_opening
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate.fourteen_seventeen_late_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate.nine_fifteen_seventeen_late_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate.returning_phase43_seven_eight_eleven_one_nine_fifteen_seventeen_late
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate.returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_seventeen_late

end PhaseFortyThreeSevenEightElevenOneNineFifteenSeventeenLate
end UniformCapLeftTailDynamics
