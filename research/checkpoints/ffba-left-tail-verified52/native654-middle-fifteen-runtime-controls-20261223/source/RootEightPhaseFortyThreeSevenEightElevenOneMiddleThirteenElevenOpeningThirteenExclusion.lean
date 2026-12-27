import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction
import Lean.PrivateName

/-! Eliminate the same-Q p13/u13 row of the third11 opening trace.
The complete phase40 cut forces its next source head at most5, while the same
phase38 word forces at least7. All whole parents and terminal cuts remain.
This is uncompiled source; no whole-third11 or P196 exclusion is claimed. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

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

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening

private theorem low_seven_aligned_source_upper (a r s g : Nat)
    (ha : a≤18) (hr : r≤1) (hs : s≤1) (hq : (a+r)/10=0)
    (hg : g=(a+1)%10+(a+r)%10)
    (hw : g%10+7+(g+s)/10≤9) : a≤5 := by
  have ha9 : a≤9 := by omega
  have haRows : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  have hrRows : r=0 ∨ r=1 := by omega
  have hsRows : s=0 ∨ s=1 := by omega
  rcases haRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrRows with rfl | rfl <;>
    rcases hsRows with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hg <;>
    subst g <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hq hw <;> omega

private theorem opening_thirteen_row_select (p u r f x w y : Nat)
    (hrows : ElevenOpeningRows p u r f x w y) (hp : p=13) (hu : u=13) :
    r=0 ∧ f=7 ∧ x=15 ∧ w=0 := by
  rcases hrows with hrow | hrow | hrow | hrow | hrow | hrow | hrow <;>
    rcases hrow with ⟨hpr,hur,hrr,hfr,hxr,hwr,hyr⟩ <;> omega

def elevenOpeningSevenTail (G : List Nat) : List Nat :=
  List.zipWith (·+·) (digits G 0++[4+exitCarry G 0])
    ((7+exitCarry G.reverse 1)::(digits G.reverse 1).reverse)

/-- Full phase40 factor, including its terminal cell. -/
theorem eleven_phase40_eight_seven_factor (G : List Nat) (hG : bounded G) :
    elevenFollowingPhase40 8 (7::G)=15::elevenOpeningSevenTail G := by
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hdiv : (7+exitCarry G.reverse 1)/10=0 := by omega
  have hmod : (7+exitCarry G.reverse 1)%10=7+exitCarry G.reverse 1 := by omega
  unfold elevenFollowingPhase40 elevenOpeningSevenTail
  rw [ffba_seven_eight_reverse_digits_cons 7 G 1]
  simp only [digits,exitCarry,List.reverse_cons,exit_append,hdiv,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]

/-- Both reverse-zero ports and the complete phase40 terminal10 force
the actual predecessor suffix to be nonempty with head at most5. -/
theorem eleven_phase40_seven_low_source_upper
    (A G W : List Nat) (hA : bounded A) (hG : bounded G) (hW : bounded W)
    (hAr : exitCarry A.reverse 1=0) (hWr : exitCarry W.reverse 1=0)
    (hGword : G=aligned A 1 1)
    (h40 : elevenFollowingPhase40 8 (7::G)=(15::W)++[10]) :
    A≠[] ∧ A.headD 0≤5 := by
  have hWne : W≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hWr
    exact (by decide : (1:Nat)≠0) hh
  obtain ⟨w,D,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hWquot : (w+exitCarry D.reverse 1)/10=0 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry] using hWr
  have hw9 : w≤9 := by omega
  have htail : elevenOpeningSevenTail G=W++[10] :=
    (List.cons.inj ((eleven_phase40_eight_seven_factor G hG).symm.trans h40)).2
  have hGne : G≠[] := by
    intro hn
    have hlen : (1:Nat)=D.length+2 := by
      simpa only [hn,hWshape,elevenOpeningSevenTail,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd,
        Nat.add_zero,Nat.add_assoc] using congrArg List.length htail
    omega
  have hAne : A≠[] := by
    intro hn
    apply hGne
    exact hGword.trans (by rw [hn] <;> rfl)
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have ha18 : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hB : bounded B := by
    intro z hz
    exact hA z (by rw [hAshape]; exact List.mem_cons_of_mem a hz)
  have hb : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hAquot : (a+exitCarry B.reverse 1)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr
  let g := (a+1)%10+(a+exitCarry B.reverse 1)%10
  let C := aligned B ((a+1)/10) 1
  have hGshape : G=g::C := by
    simpa only [hAshape,aligned_cons,g,C] using hGword
  have hC : bounded C := by
    intro z hz
    exact hG z (by rw [hGshape]; exact List.mem_cons_of_mem g hz)
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  have hwhead : w=g%10+7+(g+exitCarry C.reverse 1)/10 := by
    simpa only [hGshape,hWshape,elevenOpeningSevenTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,Nat.add_assoc] using
      (congrArg (fun X : List Nat => X.headD 0) htail).symm
  have hwupper : g%10+7+(g+exitCarry C.reverse 1)/10≤9 := by
    rw [←hwhead]
    exact hw9
  have ha5 := low_seven_aligned_source_upper a (exitCarry B.reverse 1)
    (exitCarry C.reverse 1) g ha18 hb hc hAquot rfl hwupper
  exact ⟨hAne,by simpa only [hAshape,List.headD_cons] using ha5⟩

/-- The same complete phase38 word11,6,11,13,13 forces the next head at least7.
The actual image suffix is nonempty; the remaining source may be empty. -/
theorem phase38_eleven_thirteen_thirteen_lower
    (R A : List Nat) (hR : bounded R) (hAne : A≠[])
    (h38 : phase8Prefix R 8=11::6::11::13::13::A) :
    7≤A.headD 0 := by
  obtain ⟨B,i,p,hB,hi,hcut,hstate⟩ :=
    ffba_eleven_opening_four_prefix R (13::A) hR (by intro hz; cases hz) h38
  obtain ⟨b,C,hshape,hC,hj,hcutA,hstateA⟩ :=
    o17_scan_normal_step B A i p 5 13 hB hi hAne hstate
      (by decide) (by decide) hcut.symm
  have hs8 : (b+exitCarry C.reverse 0)%10+(b+i)/10=8+exitCarry C.reverse 0 :=
    hstateA
  have hp7 : 7≤(b+exitCarry C.reverse 0)%10 := by omega
  have hhead := o17_scan_head_lower C ((b+i)/10) ((b+exitCarry C.reverse 0)%10)
  have hl := Nat.le_trans hp7 hhead
  simpa only [←hcutA] using hl

theorem phase38_phase40_thirteen_thirteen_impossible
    (R A G W : List Nat) (hR : bounded R) (hA : bounded A)
    (hG : bounded G) (hW : bounded W)
    (hAr : exitCarry A.reverse 1=0) (hWr : exitCarry W.reverse 1=0)
    (hGword : G=aligned A 1 1)
    (h38 : phase8Prefix R 8=11::6::11::13::13::A)
    (h40 : elevenFollowingPhase40 8 (7::G)=(15::W)++[10]) : False := by
  have hu := eleven_phase40_seven_low_source_upper A G W hA hG hW hAr hWr hGword h40
  have hl := phase38_eleven_thirteen_thirteen_lower R A hR hu.1 h38
  exact (by decide : ¬((7:Nat)≤5)) (Nat.le_trans hl hu.2)

abbrev MiddleThirteenElevenOpeningThirteenExcludedTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenOpeningTrace Q ∧
    ((Q 39).tail.tail.tail.headD 0=13 → (Q 39).tail.tail.tail.tail.headD 0≠13)

/-- This excludes exactly the p13/u13 row on the identical actual Q.
The whole seven-row producer is retained, together with the new contradiction. -/
theorem middle_thirteen_eleven_opening_thirteen_excluded_sources
    (Q : Nat → List Nat) (hTrace : MiddleThirteenElevenOpeningTrace Q) :
    MiddleThirteenElevenOpeningThirteenExcludedTrace Q := by
  refine ⟨hTrace,?_⟩
  intro hfirst hsecond
  obtain ⟨hJoined,h37,p,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpening,hupper,h40,h42⟩ := hTrace
  have hp : p=13 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hfirst
  have hu : u=13 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hsecond
  have hSelected := opening_thirteen_row_select p u (exitCarry A.reverse 1) f x
    (exitCarry W.reverse 1) y hOpening hp hu
  have hd : d=8 := by
    rcases hRows with h13 | h18
    · exact h13.2.2.1
    · exact False.elim ((by decide : (18:Nat)≠13) (h18.1.symm.trans hp))
  have hGselected : G=aligned A 1 1 := by
    simpa only [hu,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have h40selected : elevenFollowingPhase40 8 (7::G)=(15::W)++[10] := by
    simpa only [hd,hSelected.2.1,hSelected.2.2.1] using h40
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have hQ39selected : Q 39=11::6::11::13::13::A := by
    simpa only [hp,hu] using hQ39
  have h38 : phase8Prefix R38 8=11::6::11::13::13::A :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39selected)
  exact phase38_phase40_thirteen_thirteen_impossible R38 A G W
    hR38 hA hG hW hSelected.1 hSelected.2.2.2 hGselected h38 h40selected

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_opening_thirteen_exclusion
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
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q) := by
  have hPrior := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_opening Q h hsix hp hk7 h8
  refine ⟨hPrior,?_⟩
  intro h11 hone hTargets ho h39
  exact middle_thirteen_eleven_opening_thirteen_excluded_sources Q
    (hPrior.2 h11 hone hTargets ho h39)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_opening_thirteen_exclusion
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
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q) := by
  have hPrior := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_opening Q h P hrow12 h9 hk7 h8
  refine ⟨hPrior,?_⟩
  intro h11 hone hTargets ho h39
  exact middle_thirteen_eleven_opening_thirteen_excluded_sources Q
    (hPrior.2 h11 hone hTargets ho h39)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.eleven_phase40_eight_seven_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.eleven_phase40_seven_low_source_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.phase38_eleven_thirteen_thirteen_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.phase38_phase40_thirteen_thirteen_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.middle_thirteen_eleven_opening_thirteen_excluded_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_opening_thirteen_exclusion
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_opening_thirteen_exclusion
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
end UniformCapLeftTailDynamics
