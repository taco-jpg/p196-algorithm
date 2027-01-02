import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftySevenLargeOriginalK7Exclusion
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightTwelveZeroFollowingFourThree

/-! Expose the actual phase49 preimage already used in the original-K7
large-second proof, then attach the complementary zero-following row.
Every word and both original terminal suffixes belong to the SAME Q.
No phase47 arrival is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFortyThreeThreeLater PhaseFortySixFiftyComplete
open PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyThreeSeventeenPhase49Eight
open PhaseFiftyFourteenThirteenPreimage
open PhaseFortyEightOriginalK7FifteenEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
open PhaseFiftySevenLargeOriginalK7Exclusion
open PhaseFortyThreeSevenEvenOpening PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyEightTwelveZeroFollowingFourThree

namespace PhaseFiftySevenLargeZeroFollowingHistory

theorem phase51_seven_large_actual_phase49_fifteen
    (Q : Nat → List Nat) (C X Y : List Nat) (v : Nat)
    (hv : 7≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=7::v::Y) :
    ∃ (z : Nat) (V : List Nat), z≤9 ∧ Q 49=7::8::12::15::z::V := by
  let R : List Nat := (Q 49).drop 2
  have h49 := phase51_prefix_forces_phase49_eight Q C X h51
  have hWord49 : Q 49=7::8::R := h49.word49
  have hR : bounded R := h49.bounded49_tail
  have hReverse : exitCarry R.reverse 0=1 := h49.reverse49_tail
  have hState : Terminal16State ((7::8::R)++[4,10]) 2 := by
    simpa only [hWord49] using h49.phase48.state49
  have hEdge49 := h51.returning 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at hEdge49
  have hAligned50 := phase49_four_aligned (Q 49) (Q 50) hEdge49
  have hReverseEight : exitCarry (8::R).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hWord50 : Q 50=15::aligned (8::R) 0 0 := by
    calc
      Q 50=aligned (Q 49) 1 0 := hAligned50.2.2
      _=aligned (7::8::R) 1 0 :=
        congrArg (fun W : List Nat => aligned W 1 0) hWord49
      _=15::aligned (8::R) 0 0 := by
        simpa only [hReverseEight,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
          using (aligned_cons 7 (8::R) 1 0)
  have hTail50 : (Q 50).tail=aligned (8::R) 0 0 := by
    simpa only [List.tail_cons] using congrArg List.tail hWord50
  have hEdge50 := h51.returning 50 (by decide)
  change Accept (leftFrame (tableFrame 50) 0 8 16)
    (Q 50++[8,8]) (Q 51++[16,16]) at hEdge50
  have hBound50 : bounded (Q 50) :=
    fun z hz => hEdge50.1 z (List.mem_append_left _ hz)
  have hImage : bounded (aligned (8::R) 0 0) := by
    intro z hz
    exact hBound50 z
      (by simpa only [hWord50] using (List.mem_cons_of_mem 15 hz))
  have hBit : exitCarry (aligned (8::R) 0 0).reverse 0≤1 :=
    exit_bound (aligned (8::R) 0 0).reverse 0 (by decide)
      (fun z hz => hImage z (List.mem_reverse.mp hz))
  have hMod : (15+exitCarry (aligned (8::R) 0 0).reverse 0)%10=
      5+exitCarry (aligned (8::R) 0 0).reverse 0 := by omega
  have hResidual : phase50SevenResidual (aligned (8::R) 0 0) 15=
      (14::13::7::v::Y)++[16] := by
    simpa only [hTail50,hX] using h51.residual50
  have hMap : paddedScan (aligned (8::R) 0 0) 1 0
      (5+exitCarry (aligned (8::R) 0 0).reverse 0) 8=
      (14::13::7::v::Y)++[16] := by
    simpa only [phase50SevenResidual,paddedScan,hMod] using hResidual
  obtain ⟨z,V,hz,hRWord⟩ := phase50_original_state_seven_large_preimage
    R Y v hv hR hImage hReverse hState hMap
  have h49word : Q 49=7::8::12::15::z::V := by
    simpa only [hRWord] using hWord49
  exact ⟨z,V,hz,h49word⟩

structure SeventeenZeroFollowingOriginalHistoryData
    (Q : Nat → List Nat) (C X : List Nat) : Prop where
  earlier : SeventeenPhase51PrefixData Q C X
  opening : SevenEvenOpeningTrace Q
  opening_facts : SevenEightOpeningFacts Q
  following_zero : exitCarry ((Q 47).drop 3).reverse 1=0
  same_preimage :
    ∃ (z : Nat) (V T : List Nat),
      z≤9 ∧ Q 49=7::8::12::15::z::V ∧
      Q 47=16::11::4::3::T ∧ bounded T ∧
      exitCarry T.reverse 1=0 ∧ Terminal16State (T++[10,13]) 1 ∧
      bounded (aligned T 0 1) ∧
      paddedScan (aligned T 0 1) 0 0
        (6+exitCarry (aligned T 0 1).reverse 0) 2=(z::V)++[4]

theorem phase51_seven_large_zero_following_original_history
    (Q : Nat → List Nat) (C X Y : List Nat) (v : Nat)
    (hv : 7≤v)
    (h51 : SeventeenPhase51PrefixData Q C X)
    (hX : X=7::v::Y)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=0) :
    SeventeenZeroFollowingOriginalHistoryData Q C X := by
  obtain ⟨z,V,hz,h49word⟩ :=
    phase51_seven_large_actual_phase49_fifteen Q C X Y v hv h51 hX
  obtain ⟨hEven,hOpening,T,h47word,hT,hTr,hStateT,hTI,hResidual⟩ :=
    returning_phase49_twelve_fifteen_zero_following_source_four_three
      Q (z::V) h51.returning hsix hp hk7 h49word hFollowing
  exact
    { earlier := h51
      opening := hEven
      opening_facts := hOpening
      following_zero := hFollowing
      same_preimage := ⟨z,V,T,hz,h49word,h47word,hT,hTr,hStateT,hTI,hResidual⟩ }

#print axioms phase51_seven_large_actual_phase49_fifteen
#print axioms phase51_seven_large_zero_following_original_history
end PhaseFiftySevenLargeZeroFollowingHistory
end UniformCapLeftTailDynamics
