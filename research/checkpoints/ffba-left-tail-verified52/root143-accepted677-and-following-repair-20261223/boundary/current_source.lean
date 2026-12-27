import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
import P196.UniformCapLeftTailDynamics.ShiftedNinePadTwoReverseCarry

/-! The complete actual phase42 terminal4 cut excludes the zero/zero boundary
of the EighteenThree Forward trace. The two original physical producers remain
literal first conjuncts. Source-only; independent review and native pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads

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

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase44ZeroHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
open ShiftedNinePadTwo

private theorem positive_bit_is_one (q : Nat) (hq : q≤1) (hne : q≠0) : q=1 := by
  omega

private theorem forward_boundary_bounds (s q r e p : Nat)
    (hs : s≤1) (hq : q≤1) (hr : r=1+s)
    (he : e=2*r+q) (hp : p=e+2) (hzero : s=0 → q=1) :
    p≠4 ∧ 5≤p ∧ p≤7 ∧ (r=1 → p=5) := by
  have hp4 : 4≤p := by omega
  have hpne : p≠4 := by
    intro h4
    have hs0 : s=0 := by omega
    have hq1 := hzero hs0
    omega
  have hp5 : 5≤p := by omega
  have hp7 : p≤7 := by omega
  have hselected : r=1 → p=5 := by
    intro hr1
    have hs0 : s=0 := by omega
    have hq1 := hzero hs0
    omega
  exact ⟨hpne,hp5,hp7,hselected⟩

/-- The genuine phase42 input11/9 has the complete low1/high0 padded
residual. The terminal2 source pad and its actual carry are retained. -/
theorem phase42_nine_zero_complete_factor
    (C : List Nat) (hzero : exitCarry C.reverse 0=0) :
    elevenFollowingPhase42 (11::9::C)=5::1::ninePadTwo C := by
  unfold elevenFollowingPhase42 ninePadTwo
  rw [ffba_seven_eight_reverse_digits_cons 11 (9::C) 0,
    ffba_seven_eight_reverse_digits_cons 9 C 0] <;>
    simp only [digits,exitCarry,List.reverse_cons,exit_append,hzero,
      List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,Nat.zero_add]

/-- The target's actual terminal4 is part of the residual equality.
Only the already-nonempty R is split; the source C and R.tail may be empty. -/
theorem phase42_nine_zero_complete_cut
    (C R : List Nat) (hRne : R≠[])
    (hzero : exitCarry C.reverse 0=0)
    (h42 : elevenFollowingPhase42 (11::9::C)=(5::R)++[4]) :
    ninePadTwo C=R.tail++[4] := by
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hwhole := (phase42_nine_zero_complete_factor C hzero).symm.trans h42
  simpa only [hRshape,List.cons_append,List.tail_cons] using
    congrArg (fun X : List Nat => X.tail.tail) hwhole

/-- Removing the actual final4 preserves the reverse-zero outlet.
The obstruction is supplied by the separate generic padded-word theorem. -/
theorem phase42_nine_zero_tail_reverse_ne_zero
    (C R : List Nat) (hC : bounded C) (hRne : R≠[])
    (hzero : exitCarry C.reverse 0=0)
    (h42 : elevenFollowingPhase42 (11::9::C)=(5::R)++[4]) :
    exitCarry R.tail.reverse 0≠0 := by
  have hcut := phase42_nine_zero_complete_cut C R hRne hzero h42
  have hne := nine_pad_two_reverse_exit_ne_zero C hC hzero
  have hexit : exitCarry (ninePadTwo C).reverse 0=exitCarry R.tail.reverse 0 := by
    rw [hcut] <;>
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  intro hzeroTarget
  exact hne (hexit.trans hzeroTarget)

abbrev MiddleThirteenElevenEighteenThreeBoundaryTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenEighteenThreeForwardTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=3 →
    (exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0=0 →
      exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1) ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0≠4 ∧
    5≤(Q 45).tail.tail.tail.tail.tail.headD 0 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0≤7 ∧
    ((Q 43).tail.tail.tail.tail.tail.headD 0=1 →
      (Q 45).tail.tail.tail.tail.tail.headD 0=5))

/-- The full Forward producer stays first. All carries and all following
coefficients are the original Q suffixes, including the complete terminal4. -/
theorem middle_thirteen_eleven_eighteen_three_boundary_sources
    (Q : Nat → List Nat)
    (hKeep : MiddleThirteenElevenEighteenThreeForwardTrace Q) :
    MiddleThirteenElevenEighteenThreeBoundaryTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hThree
  obtain ⟨hZActual,hRhead,hEhead,hPhead,hsBound,hqBound,hp4,hp7⟩ :=
    hKeep.2 hThree
  have hResidue : MiddleThirteenElevenPhase42ResidueTrace Q := hKeep.1.1
  have hOpening : MiddleThirteenElevenOpeningTrace Q := hResidue.1.1.1
  obtain ⟨hJoined,h37,p,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpeningRows,hupper,h40,h42⟩ := hOpening
  have hu : u=3 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hThree
  have selected := eighteen_three_opening_row_select p u (exitCarry A.reverse 1) f x
    (exitCarry W.reverse 1) y hOpeningRows hu
  have hy : y=11 := selected.2.2.2.2.2
  have hZ9 : Z.headD 0=9 := by
    simpa only [hQ42,List.tail_cons] using hZActual
  have hZne : Z≠[] := by
    intro hn
    have hb : (0:Nat)=9 := by
      simpa only [hn,List.headD_nil] using hZ9
    exact (by decide : (0:Nat)≠9) hb
  obtain ⟨z,C,hZcons⟩ := List.exists_cons_of_ne_nil hZne
  have hz : z=9 := by
    simpa only [hZcons,List.headD_cons] using hZ9
  have hZshape : Z=9::C := hZcons.trans (congrArg (fun n : Nat => n::C) hz)
  have hC : bounded C := by
    intro a ha
    exact hZ a (by rw [hZshape]; exact List.mem_cons_of_mem 9 ha)
  have h42selected : elevenFollowingPhase42 (11::9::C)=(5::R)++[4] := by
    simpa only [hy,hZshape] using h42
  have hqBoundR : exitCarry R.tail.reverse 0≤1 := by
    simpa only [hQ43,List.tail_cons] using hqBound
  have hzero :
      exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0=0 →
      exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1 := by
    intro hs0
    have hCzero : exitCarry C.reverse 0=0 := by
      simpa only [hQ42,hZshape,List.tail_cons] using hs0
    have hqne := phase42_nine_zero_tail_reverse_ne_zero C R hC hRne hCzero h42selected
    have hq1 := positive_bit_is_one (exitCarry R.tail.reverse 0) hqBoundR hqne
    simpa only [hQ43,List.tail_cons] using hq1
  have hpnew := forward_boundary_bounds
    (exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0)
    (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0)
    ((Q 43).tail.tail.tail.tail.tail.headD 0)
    ((Q 44).tail.tail.tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.tail.tail.headD 0)
    hsBound hqBound hRhead hEhead hPhead hzero
  exact ⟨hzero,hpnew⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((((((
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
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_forward Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_boundary_sources Q
    (old.2 h11 hr hMid h13 hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((((((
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
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_forward Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_boundary_sources Q
    (old.2 h11 hr hMid h13 hEleven)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads.phase42_nine_zero_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads.phase42_nine_zero_complete_cut
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads.phase42_nine_zero_tail_reverse_ne_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads.middle_thirteen_eleven_eighteen_three_boundary_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_boundary
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_boundary

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads
end UniformCapLeftTailDynamics
