import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

/-! Same-Q phase39 fifth3 forces a correlated following source head and two
actual reverse outlets. Complete old physical parents and terminal cuts remain.
Source-only; independent review and native verification are pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads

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

macro "eighteen_three_opening_row_select" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.opening_three_row_select))

theorem phase42_nine_forward_heads
    (W Z R : List Nat) (hW : bounded W) (hZ : bounded Z)
    (hW9 : W.headD 0=9) (hWt : exitCarry W.tail.reverse 1=0)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned W 1 1)
    (hRne : R≠[])
    (h42 : elevenFollowingPhase42 (11::Z)=(5::R)++[4]) :
    Z.headD 0=9 ∧ R.headD 0=1+exitCarry Z.tail.reverse 0 ∧
      exitCarry Z.tail.reverse 0≤1 := by
  have hWne : W≠[] := by
    intro hn
    have he : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hW9
    omega
  obtain ⟨a,D,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have ha : a=9 := by simpa only [hWshape,List.headD_cons] using hW9
  have hDr : exitCarry D.reverse 1=0 := by
    simpa only [hWshape,List.tail_cons] using hWt
  let C := N152CarrySeparation.NeutralRunInverse.aligned D 1 1
  have hZshape : Z=9::C := by
    simpa only [hWshape,ha,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hDr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,C] using hZword
  have hC : bounded C := by
    intro q hq
    exact hZ q (by rw [hZshape]; exact List.mem_cons_of_mem 9 hq)
  have hs : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun q hq => hC q (List.mem_reverse.mp hq))
  have hdiv : (9+exitCarry C.reverse 0)/10=exitCarry C.reverse 0 := by omega
  have hmod : (11+exitCarry C.reverse 0)%10=1+exitCarry C.reverse 0 := by omega
  obtain ⟨r,E,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hfactor := h42
  unfold elevenFollowingPhase42 at hfactor
  rw [ffba_seven_eight_reverse_digits_cons 11 Z 0] at hfactor
  have hhead : r=1+exitCarry C.reverse 0 := by
    simpa only [hZshape,hRshape,digits,exitCarry,List.reverse_cons,exit_append,
      List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hdiv,hmod,Nat.zero_add] using
      (congrArg (fun L : List Nat => L.tail.headD 0) hfactor).symm
  simpa only [hZshape,hRshape,List.headD_cons,List.tail_cons] using
    (show (9:Nat)=9 ∧ r=1+exitCarry C.reverse 0 ∧ exitCarry C.reverse 0≤1 from
      ⟨rfl,hhead,hs⟩)

theorem phase44_one_two_forward_heads
    (R E P : List Nat) (hR : bounded R) (hE : bounded E)
    (hRne : R≠[]) (hPne : P≠[])
    (hsmall : R.headD 0=1 ∨ R.headD 0=2)
    (hEword : E=N152CarrySeparation.NeutralRunInverse.aligned R 0 0)
    (h44 : thirteenElevenPhase44Tail E=P++[16]) :
    E.headD 0=2*R.headD 0+exitCarry R.tail.reverse 0 ∧
    P.headD 0=E.headD 0+2 ∧ exitCarry R.tail.reverse 0≤1 ∧
    4≤P.headD 0 ∧ P.headD 0≤7 := by
  obtain ⟨r,A,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hrsmall : r=1 ∨ r=2 := by simpa only [hRshape,List.headD_cons] using hsmall
  have hA : bounded A := by
    intro q hq
    exact hR q (by rw [hRshape]; exact List.mem_cons_of_mem r hq)
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun q hq => hA q (List.mem_reverse.mp hq))
  have hrdiv : r/10=0 := by omega
  have hrmod : r%10=r := by omega
  have hrrmod : (r+exitCarry A.reverse 0)%10=r+exitCarry A.reverse 0 := by omega
  let e := 2*r+exitCarry A.reverse 0
  let B := N152CarrySeparation.NeutralRunInverse.aligned A 0 0
  have heexpr : r+(r+exitCarry A.reverse 0)=e := by dsimp [e]; omega
  have hEshape : E=e::B := by
    simpa only [hRshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      Nat.add_zero,hrdiv,hrmod,hrrmod,heexpr,B] using hEword
  have hB : bounded B := by
    intro q hq
    exact hE q (by rw [hEshape]; exact List.mem_cons_of_mem e hq)
  have hz : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun q hq => hB q (List.mem_reverse.mp hq))
  have helo : 2≤e := by dsimp [e]; omega
  have hehi : e≤5 := by dsimp [e]; omega
  have hemod : (e+1)%10=e+1 := by omega
  have hediv : (e+exitCarry B.reverse 0)/10=0 := by omega
  obtain ⟨p,C,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p=e+2 := by
    have hphead : p=(e+1)%10+1+(e+exitCarry B.reverse 0)/10 := by
      simpa only [hEshape,hPshape,thirteenElevenPhase44Tail,digits,
        List.cons_append,List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_assoc] using
        (congrArg (fun X : List Nat => X.headD 0) h44).symm
    rw [hemod,hediv] at hphead
    omega
  have hp4 : 4≤p := by omega
  have hp7 : p≤7 := by omega
  simpa only [hRshape,hEshape,hPshape,List.headD_cons,List.tail_cons,e] using
    (show e=2*r+exitCarry A.reverse 0 ∧ p=e+2 ∧ exitCarry A.reverse 0≤1 ∧
      4≤p ∧ p≤7 from ⟨rfl,hp,hr,hp4,hp7⟩)

abbrev MiddleThirteenElevenEighteenThreeForwardTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenEighteenThreeTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=3 →
    (Q 42).tail.tail.tail.tail.tail.headD 0=9 ∧
    (Q 43).tail.tail.tail.tail.tail.headD 0=1+exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0 ∧
    (Q 44).tail.tail.tail.tail.tail.headD 0=2*(Q 43).tail.tail.tail.tail.tail.headD 0+exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0=(Q 44).tail.tail.tail.tail.tail.headD 0+2 ∧
    exitCarry (Q 42).tail.tail.tail.tail.tail.tail.reverse 0≤1 ∧
    exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0≤1 ∧
    4≤(Q 45).tail.tail.tail.tail.tail.headD 0 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0≤7)

theorem middle_thirteen_eleven_eighteen_three_forward_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenElevenEighteenThreeTrace Q) :
    MiddleThirteenElevenEighteenThreeForwardTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hThree
  obtain ⟨hAne,hAfive,hAt,hGeleven,hWnine,hWtail⟩ := hKeep.2 hThree
  have hResidue : MiddleThirteenElevenPhase42ResidueTrace Q := hKeep.1
  have hOpening : MiddleThirteenElevenOpeningTrace Q := hResidue.1.1.1
  obtain ⟨hJoined,h37,p,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpeningRows,hupper,h40,h42⟩ := hOpening
  have hu : u=3 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hThree
  have selected := eighteen_three_opening_row_select p u (exitCarry A.reverse 1) f x
    (exitCarry W.reverse 1) y hOpeningRows hu
  have hy : y=11 := selected.2.2.2.2.2
  have hW9 : W.headD 0=9 := by simpa only [hQ41,List.tail_cons] using hWnine
  have hWt : exitCarry W.tail.reverse 1=0 := by
    simpa only [hQ41,List.tail_cons] using hWtail
  have h42selected : elevenFollowingPhase42 (11::Z)=(5::R)++[4] := by
    simpa only [hy] using h42
  have hs42 := phase42_nine_forward_heads W Z R hW hZ hW9 hWt hZword hRne h42selected
  have hRsmall : R.headD 0=1 ∨ R.headD 0=2 := by
    have he : R.headD 0=1+exitCarry Z.tail.reverse 0 := hs42.2.1
    have hb : exitCarry Z.tail.reverse 0≤1 := hs42.2.2
    rcases Nat.eq_or_lt_of_le hb with hOne | hLt
    · exact Or.inr (by simpa only [hOne,Nat.reduceAdd] using he)
    · have hZero : exitCarry Z.tail.reverse 0=0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hLt)
      exact Or.inl (by simpa only [hZero,Nat.add_zero] using he)
  have hFive : MiddleThirteenElevenFiveTrace Q := hJoined.2.2.2.2.2
  obtain ⟨R0,E0,P0,Y0,hFive42,hFive43,hQ44,hQ45,hR0,hE0,hP0,hY0,
    hR0ne,hP0ne,hE0word,hR0f,hR0r,hP0f,hP0r,hFive42map,hFive44,hTail44⟩ := hFive
  have hRR : R0=R := by
    simpa only [hQ43,List.tail_cons] using
      (congrArg (fun X : List Nat => X.tail.tail.tail.tail.tail) hFive43).symm
  have hR0small : R0.headD 0=1 ∨ R0.headD 0=2 := by simpa only [hRR] using hRsmall
  have hs44raw := phase44_one_two_forward_heads R0 E0 P0 hR0 hE0 hR0ne hP0ne
    hR0small hE0word hTail44
  have hs44 : E0.headD 0=2*R.headD 0+exitCarry R.tail.reverse 0 ∧
      P0.headD 0=E0.headD 0+2 ∧ exitCarry R.tail.reverse 0≤1 ∧
      4≤P0.headD 0 ∧ P0.headD 0≤7 := by simpa only [hRR] using hs44raw
  simpa only [hQ42,hQ43,hQ44,hQ45,List.tail_cons] using
    (show Z.headD 0=9 ∧ R.headD 0=1+exitCarry Z.tail.reverse 0 ∧
      E0.headD 0=2*R.headD 0+exitCarry R.tail.reverse 0 ∧
      P0.headD 0=E0.headD 0+2 ∧ exitCarry Z.tail.reverse 0≤1 ∧
      exitCarry R.tail.reverse 0≤1 ∧ 4≤P0.headD 0 ∧ P0.headD 0≤7 from
      ⟨hs42.1,hs42.2.1,hs44.1,hs44.2.1,hs42.2.2,
        hs44.2.2.1,hs44.2.2.2.1,hs44.2.2.2.2⟩)

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_forward
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((((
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
      MiddleThirteenElevenEighteenThreeForwardTrace Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_forward_sources Q
    (old.2 h11 hr hMid h13 hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_forward
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((((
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
      MiddleThirteenElevenEighteenThreeForwardTrace Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_forward_sources Q
    (old.2 h11 hr hMid h13 hEleven)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads.phase42_nine_forward_heads
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads.phase44_one_two_forward_heads
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads.middle_thirteen_eleven_eighteen_three_forward_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_forward
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three_forward

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
end UniformCapLeftTailDynamics
