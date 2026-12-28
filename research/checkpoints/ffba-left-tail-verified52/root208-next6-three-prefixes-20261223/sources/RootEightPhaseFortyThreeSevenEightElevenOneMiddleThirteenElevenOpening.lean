import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction
import Lean.PrivateName

/-! Same-Q phase39-third11 refinement. This source preserves both whole physical
parents and all phase40/42 terminal cuts. Seven correlated next-source rows
remain; it does not exclude the whole branch. Native verification is pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening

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

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseEightSixteenPrefix

macro "ffba_eleven_opening_high_selection" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor.high_five_selection))
macro "ffba_eleven_opening_high_inlet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor.high_five_next_inlet))
macro "ffba_eleven_opening_scan_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_upper))

macro "ffba_eleven_opening_four_prefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.four_prefix_state))

def ElevenOpeningRows (p u r f x w a : Nat) : Prop :=
  (p=13 ∧ u=10 ∧ r=1 ∧ f=2 ∧ x=10 ∧ w=1 ∧ a=2) ∨
  (p=13 ∧ u=15 ∧ r=0 ∧ f=11 ∧ x=10 ∧ w=1 ∧ a=2) ∨
  (p=13 ∧ u=13 ∧ r=0 ∧ f=7 ∧ x=15 ∧ w=0 ∧ a=11) ∨
  (p=18 ∧ u=0 ∧ r=1 ∧ f=2 ∧ x=10 ∧ w=1 ∧ a=2) ∨
  (p=18 ∧ u=5 ∧ r=0 ∧ f=11 ∧ x=10 ∧ w=1 ∧ a=2) ∨
  (p=18 ∧ u=3 ∧ r=0 ∧ f=7 ∧ x=15 ∧ w=0 ∧ a=11) ∨
  (p=18 ∧ u=7 ∧ r=1 ∧ f=16 ∧ x=15 ∧ w=0 ∧ a=11)

private theorem eleven_phase40_scalar_rows (p q d u r s f x w a : Nat)
    (hu : u≤18) (hr : r≤1) (hs : s≤1)
    (hbase : (p=13 ∧ q=1 ∧ d=8) ∨ (p=18 ∧ q=0 ∧ d=17))
    (hquot : (u+r)/10=q)
    (hf : f=(u+1)%10+(u+r)%10)
    (hx : x=(f+d/10)%10+(d+(f+s)/10)%10)
    (hhigh : HighFiveRows x w a) (hupper : p=13 → u≤15) :
    ElevenOpeningRows p u r f x w a := by
  have huRows : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 ∨ u=15 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
  have hrRows : r=0 ∨ r=1 := by omega
  have hsRows : s=0 ∨ s=1 := by omega
  rcases hbase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases hhigh with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    rcases huRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrRows with rfl | rfl <;>
    rcases hsRows with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hf <;>
    subst f <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hquot hx <;>
    simp only [ElevenOpeningRows] <;> first | decide | omega

/-- The actual phase38 word 11,6,11,13 has following head at most15.
The nonempty condition applies to the actual remaining image, including its pad. -/
theorem phase38_eleven_six_eleven_thirteen_upper
    (R U : List Nat) (hR : bounded R) (hU : U≠[])
    (hmap : phase8Prefix R 8=11::6::11::13::U) :
    U.headD 0≤15 := by
  obtain ⟨A,i,p,hA,hi,hcut,hstate⟩ :=
    ffba_eleven_opening_four_prefix R U hR hU hmap
  have hupper := ffba_eleven_opening_scan_upper A i p 5 hA hstate
  simpa only [←hcut,Nat.reduceAdd] using hupper

abbrev MiddleThirteenElevenOpeningTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenJoinedTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q ∧
  ∃ (p d u f x y : Nat) (A G W Z R : List Nat),
    Q 39=11::6::11::p::u::A ∧ Q 40=2::14::3::d::f::G ∧
    Q 41=10::7::8::11::x::W ∧ Q 42=1::15::17::3::y::Z ∧
    Q 43=6::7::14::11::5::R ∧
    bounded A ∧ bounded G ∧ bounded W ∧ bounded Z ∧ bounded R ∧ R≠[] ∧
    G=aligned A ((u+1)/10) 1 ∧ Z=aligned W 1 1 ∧
    ElevenFollowingRows p (exitCarry (u::A).reverse 1) d
      (exitCarry (d::f::G).reverse 1) ∧
    HighFiveRows x (exitCarry W.reverse 1) y ∧
    ElevenOpeningRows p u (exitCarry A.reverse 1) f x (exitCarry W.reverse 1) y ∧
    (p=13 → u≤15) ∧
    elevenFollowingPhase40 d (f::G)=(x::W)++[10] ∧
    elevenFollowingPhase42 (y::Z)=(5::R)++[4]

/-- Join the complete predecessor and target5 traces on their identical Q43 word.
All seven surviving rows refer to actual suffixes of the same Q. -/
theorem middle_thirteen_eleven_opening_sources
    (Q : Nat → List Nat) (hJoined : MiddleThirteenElevenJoinedTrace Q)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q) :
    MiddleThirteenElevenOpeningTrace Q := by
  have hJoinedFull := hJoined
  obtain ⟨hKeep,hNew,h40,hLower,hPre,hFive⟩ := hJoined
  obtain ⟨P,D,R,N,L,M,B,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hfollowing⟩ := hPre
  obtain ⟨hP,hD,hR,hN,hL,hPr,hRr,hDword,hCut40,hNword,hCut42,hMword,hMshape,
    p,d,U,F,X,Y,K,hPshape,hDshape,hRshape,hNshape,hLshape,
    hU,hF,hX,hY,hK,hFword,hYword,hBword,hXr,hKr,hRows,hCut40F,hCut42F⟩ :=
    hfollowing
  obtain ⟨R5,E5,P5,Y5,hQ42five,hQ43five,hQ44five,hQ45five,
    hR5,hE5,hP5,hY5,hR5ne,hRestFive⟩ := hFive
  have hKfive : K=5::R5 := by
    simpa only [hLshape,List.cons.injEq,true_and] using hQ43.symm.trans hQ43five
  have h42five : elevenFollowingPhase42 Y=(5::R5)++[4] := by
    simpa only [hKfive] using hCut42F
  have hXne : X≠[] := by
    intro hn
    have hYempty : Y=[] := hYword.trans (by rw [hn] <;> rfl)
    have hlen : (1:Nat)=R5.length+2 := by
      simpa only [hYempty,elevenFollowingPhase42,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append,Nat.reduceAdd,
        Nat.add_zero,Nat.add_assoc] using congrArg List.length h42five
    exact Nat.noConfusion (Nat.succ.inj hlen)
  obtain ⟨x,W,hXshape⟩ := List.exists_cons_of_ne_nil hXne
  have hx18 : x≤18 := hX x (by rw [hXshape]; exact List.mem_cons_self)
  have hW : bounded W := by
    intro z hz
    exact hX z (by rw [hXshape]; exact List.mem_cons_of_mem x hz)
  have hw : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
    (fun z hz => hW z (List.mem_reverse.mp hz))
  have hXquot : (x+exitCarry W.reverse 1)/10=1 := by
    simpa only [hXshape,List.reverse_cons,exit_append,exitCarry] using hXr
  let y := (x+1)%10+(x+exitCarry W.reverse 1)%10
  let Z := aligned W ((x+1)/10) 1
  have hYshape : Y=y::Z := by
    simpa only [hXshape,aligned_cons,y,Z] using hYword
  have hy18 : y≤18 := hY y (by rw [hYshape]; exact List.mem_cons_self)
  have hZ : bounded Z := by
    intro z hz
    exact hY z (by rw [hYshape]; exact List.mem_cons_of_mem y hz)
  have hz0 : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun z hz => hZ z (List.mem_reverse.mp hz))
  have hyhead : y%10+3+(y+exitCarry Z.reverse 0)/10=5 := by
    simpa only [hYshape,elevenFollowingPhase42,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,Nat.add_assoc] using
      congrArg (fun T : List Nat => T.headD 0) h42five
  have hyset := ffba_middle_thirteen_five_source_heads y (exitCarry Z.reverse 0)
    hy18 hz0 hyhead
  have hHigh : HighFiveRows x (exitCarry W.reverse 1) y :=
    ffba_eleven_opening_high_selection x (exitCarry W.reverse 1) y
      hx18 hw hXquot rfl hyset
  have hxnext := ffba_eleven_opening_high_inlet x (exitCarry W.reverse 1) y hHigh
  have hZword : Z=aligned W 1 1 := by
    dsimp only [Z]
    rw [hxnext]
  have hUne : U≠[] := by
    intro hn
    have hFempty : F=[] := hFword.trans (by rw [hn] <;> rfl)
    have hlen : (1:Nat)=W.length+2 := by
      simpa only [hFempty,hXshape,elevenFollowingPhase40,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append,Nat.reduceAdd,
        Nat.add_zero,Nat.add_assoc] using congrArg List.length hCut40F
    exact Nat.noConfusion (Nat.succ.inj hlen)
  obtain ⟨u,A,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have hu18 : u≤18 := hU u (by rw [hUshape]; exact List.mem_cons_self)
  have hA : bounded A := by
    intro z hz
    exact hU z (by rw [hUshape]; exact List.mem_cons_of_mem u hz)
  have ha1 : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  let f := (u+1)%10+(u+exitCarry A.reverse 1)%10
  let G := aligned A ((u+1)/10) 1
  have hFshape : F=f::G := by
    simpa only [hUshape,aligned_cons,f,G] using hFword
  have hG : bounded G := by
    intro z hz
    exact hF z (by rw [hFshape]; exact List.mem_cons_of_mem f hz)
  have hg1 : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hUquot : (u+exitCarry A.reverse 1)/10=exitCarry U.reverse 1 := by
    simp only [hUshape,List.reverse_cons,exit_append,exitCarry]
  have hxhead : x=(f+d/10)%10+(d+(f+exitCarry G.reverse 1)/10)%10 := by
    simpa only [hFshape,hXshape,elevenFollowingPhase40,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry] using
      (congrArg (fun T : List Nat => T.headD 0) hCut40F).symm
  have hbase : (p=13 ∧ exitCarry U.reverse 1=1 ∧ d=8) ∨
      (p=18 ∧ exitCarry U.reverse 1=0 ∧ d=17) := by
    rcases hRows with h13 | h18
    · exact Or.inl ⟨h13.1,h13.2.1,h13.2.2.1⟩
    · exact Or.inr ⟨h18.1,h18.2.1,h18.2.2.1⟩
  have hupper : p=13 → u≤15 := by
    intro hp13
    obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
      hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
    have hQ39selected : Q 39=11::6::11::13::U := by
      simpa only [hPshape,hp13] using hQ39
    have h38 : phase8Prefix R38 8=11::6::11::13::U :=
      hL39word.symm.trans (hQ39actual.symm.trans hQ39selected)
    have hb := phase38_eleven_six_eleven_thirteen_upper R38 U hR38 hUne h38
    simpa only [hUshape,List.headD_cons] using hb
  have hOpening : ElevenOpeningRows p u (exitCarry A.reverse 1) f x
      (exitCarry W.reverse 1) y :=
    eleven_phase40_scalar_rows p (exitCarry U.reverse 1) d u
      (exitCarry A.reverse 1) (exitCarry G.reverse 1) f x (exitCarry W.reverse 1) y
      hu18 ha1 hg1 hbase hUquot rfl hxhead hHigh hupper
  refine ⟨hJoinedFull,h37,p,d,u,f,x,y,A,G,W,Z,R5,?_,?_,?_,?_,hQ43five,
    hA,hG,hW,hZ,hR5,hR5ne,rfl,hZword,?_,hHigh,hOpening,hupper,?_,?_⟩
  · simpa only [hPshape,hUshape] using hQ39
  · simpa only [hDshape,hFshape] using hQ40
  · simpa only [hRshape,hXshape] using hQ41
  · simpa only [hNshape,hYshape] using hQ42
  · simpa only [hUshape,hDshape,hFshape] using hRows
  · simpa only [hFshape,hXshape] using hCut40F
  · simpa only [hYshape] using h42five

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((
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
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q) := by
  have hPrior := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven Q h hsix hp hk7 h8
  refine ⟨hPrior,?_⟩
  intro h11 hone hTargets ho h39
  exact middle_thirteen_eleven_opening_sources Q
    (hPrior.2.2.2 h11 hone hTargets ho h39) hPrior.2.2.1.2

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_opening
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((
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
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q) := by
  have hPrior := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven Q h P hrow12 h9 hk7 h8
  refine ⟨hPrior,?_⟩
  intro h11 hone hTargets ho h39
  exact middle_thirteen_eleven_opening_sources Q
    (hPrior.2.2.2 h11 hone hTargets ho h39) hPrior.2.2.1.2

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening.phase38_eleven_six_eleven_thirteen_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening.middle_thirteen_eleven_opening_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_opening
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_opening
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
end UniformCapLeftTailDynamics
