import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPhase49Eight
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourteenThirteenPreimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreePhase49TwelveExclusion

/-! The original K3 history excludes the whole literal phase53 prefix
[9,5,17]. The accepted complete phase51 prefix and phase49 state are
joined to the full phase50 preimage theorem on the same canonical word.
The state2 suffix [4,10] excludes the alternative phase49 third17.
The remaining third12 prefix is passed to the existing K3 obstruction.
No condition on the later C, phase61 head, or following ports is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseFortySixFiftyComplete
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSixtySources
open PhaseFiftyThreeSeventeenEarlierPrefix PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyFourteenThirteenPreimage PhaseFortyThreeThreePhase49TwelveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyThreeSeventeenOriginalK3Exclusion

private theorem phase49_twelve_from_complete_prefix
    (Q : Nat → List Nat) (C X : List Nat)
    (h : SeventeenPhase49EightData Q C X) :
    ∃ S : List Nat, Q 49=7::8::12::S := by
  let R := (Q 49).drop 2
  have h49 : Q 49=7::8::R := h.word49
  have hR : bounded R := h.bounded49_tail
  have hReverse : exitCarry R.reverse 0=1 := h.reverse49_tail
  have hEightReverse : exitCarry (8::R).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have he49 := h.earlier.returning 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at he49
  have hAligned := (phase49_four_aligned (Q 49) (Q 50) he49).2.2
  have h50 : Q 50=15::aligned (8::R) 0 0 := by
    rw [h49,aligned_cons,hEightReverse] at hAligned
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hAligned
  have he50 := h.earlier.returning 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at he50
  have h50Bound : bounded (Q 50) :=
    fun x hx => he50.1 x (List.mem_append_left _ hx)
  have hImage : bounded (aligned (8::R) 0 0) := by
    intro x hx
    apply h50Bound x
    rw [h50]
    exact List.mem_cons_of_mem 15 hx
  have hImageCarry : exitCarry (aligned (8::R) 0 0).reverse 0≤1 :=
    exit_bound (aligned (8::R) 0 0).reverse 0 (by decide)
      (fun x hx => hImage x (List.mem_reverse.mp hx))
  have hPadding :
      (15+exitCarry (aligned (8::R) 0 0).reverse 0)%10=
        5+exitCarry (aligned (8::R) 0 0).reverse 0 := by
    have hCases : exitCarry (aligned (8::R) 0 0).reverse 0=0 ∨
        exitCarry (aligned (8::R) 0 0).reverse 0=1 := by omega
    rcases hCases with hz|ho
    · simp only [hz,Nat.reduceAdd,Nat.reduceMod]
    · simp only [ho,Nat.reduceAdd,Nat.reduceMod]
  have hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
        (14::13::X)++[16] := by
    have hh := h.earlier.residual50
    change paddedScan (Q 50).tail 1 0
      ((15+exitCarry (Q 50).tail.reverse 0)%10) 8=
        (14::13::X)++[16] at hh
    simpa only [h50,List.tail_cons,hPadding] using hh
  have hState : Terminal16State ((7::8::R)++[4,10]) 2 := by
    have hh := h.phase48.state49
    rw [h49] at hh
    exact hh
  have hFive : Terminal16State ((8::R)++[4,10]) 5 := by
    have hh := terminal16_normal_step ((8::R)++[4,10]) 2 7
      (by simpa only [List.cons_append] using hState)
      (by decide) (by decide)
    exact hh
  have hThree : Terminal16State (R++[4,10]) 3 := by
    have hh := terminal16_normal_step (R++[4,10]) 5 8
      (by simpa only [List.cons_append] using hFive)
      (by decide) (by decide)
    exact hh
  obtain ⟨S,hS,hSI,hCases⟩ :=
    phase50_head_eight_fourteen_thirteen_preimage R X hR hImage hReverse hMap
  rcases hCases with ⟨hTwelve,hSr,hRest⟩|⟨hSeventeen,hSr,hRest⟩
  · exact ⟨S,by simpa only [hTwelve] using h49⟩
  · have hh := terminal16_head_bounds ((17::S)++[4,10]) 3
      (by simpa only [hSeventeen] using hThree)
    have hz : (17:Nat)≤13 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh.2
    exact False.elim ((by decide : ¬((17:Nat)≤13)) hz)

theorem three_later_phase53_seventeen_impossible
    (Q : Nat → List Nat) (C : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hLater : ThreeLaterTrace Q) (hSixty : ThreeSixtySourceTrace Q)
    (h53 : Q 53=[9,5,17]++C) : False := by
  obtain ⟨X,hPrefix⟩ :=
    phase53_seventeen_phase51_complete_prefix Q C hReturn hSixty h53
  have hEight := phase51_prefix_forces_phase49_eight Q C X hPrefix
  obtain ⟨S,h49⟩ := phase49_twelve_from_complete_prefix Q C X hEight
  exact three_later_phase49_seven_eight_twelve_impossible Q S hLater h49

theorem returning_phase43_three_phase53_seventeen_impossible
    (Q : Nat → List Nat) (C : List Nat)
    (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3)
    (h53 : Q 53=[9,5,17]++C) : False := by
  obtain ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,
    hSeven,hSame,hFollowing,hTrailing,hPairs,hTargets,hTriple,hPrefix,
    h5153,h5455,h5660,h60Rows,hSixty⟩ :=
      returning_phase43_three_sixty_sources Q h hsix hp hk3
  exact three_later_phase53_seventeen_impossible Q C h hLater hSixty h53

#print axioms three_later_phase53_seventeen_impossible
#print axioms returning_phase43_three_phase53_seventeen_impossible
end PhaseFiftyThreeSeventeenOriginalK3Exclusion
end UniformCapLeftTailDynamics
