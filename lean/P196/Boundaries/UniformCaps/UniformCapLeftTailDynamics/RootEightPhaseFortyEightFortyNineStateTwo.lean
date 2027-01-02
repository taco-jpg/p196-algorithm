import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete

/-! The original complete phase48 map gives a literal state2 witness
with suffix [4,10]. Its phase49 prefix7,4 is incompatible with the SAME
remaining word's reverse inlet0/value0. The coefficient4 is a deficit,
not a normal cell. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseFortySixFiftyComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyEightFortyNineStateTwo

private theorem state_two_balance (r : Nat) : (1+r)+1=2+r := by omega

structure ReturningPhase49StateTwoData (Q : Nat → List Nat) : Prop where
  returning : ReturningLeftCap 0 Q
  edge48 : Accept (leftFrame (tableFrame 48) 0 2 4)
    (Q 48++[2,2]) (Q 49++[4,4])
  bounded48 : bounded (Q 48)
  bounded49 : bounded (Q 49)
  map48 : paddedScan (Q 48) 1 0 (1+exitCarry (Q 48).reverse 0) 2=Q 49++[4]
  state49 : Terminal16State (Q 49++[4,10]) 2

theorem returning_phase49_state_two
    (Q : Nat → List Nat) (hReturn : ReturningLeftCap 0 Q) :
    ReturningPhase49StateTwoData Q := by
  have he48 := hReturn 48 (by decide)
  change Accept (leftFrame (tableFrame 48) 0 2 4)
    (Q 48++[2,2]) (Q 49++[4,4]) at he48
  have he49 := hReturn 49 (by decide)
  change Accept (leftFrame (tableFrame 49) 0 4 8)
    (Q 49++[4,4]) (Q 50++[8,8]) at he49
  have h48 : bounded (Q 48) :=
    fun x hx => he48.1 x (List.mem_append_left _ hx)
  have h49 : bounded (Q 49) :=
    fun x hx => he49.1 x (List.mem_append_left _ hx)
  have hMap := phase48_two_prefix (Q 48) (Q 49) he48
  change paddedScan (Q 48) 1 0
    (1+exitCarry (Q 48).reverse 0) 2=Q 49++[4] at hMap
  have hState := padded_terminal16_state (Q 48) (Q 49++[4])
    1 0 (1+exitCarry (Q 48).reverse 0) 2 2
    h48 (by decide) (by decide) (by decide)
    (state_two_balance (exitCarry (Q 48).reverse 0)) hMap.symm
  have hState49 : Terminal16State (Q 49++[4,10]) 2 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hState
  exact ⟨hReturn,he48,h48,h49,hMap,hState49⟩

theorem phase49_seven_four_zero_impossible
    (R : List Nat)
    (hState : Terminal16State ((7::4::R)++[4,10]) 2)
    (hR : exitCarry R.reverse 0=0) : False := by
  have hFive : Terminal16State ((4::R)++[4,10]) 5 := by
    have hh := terminal16_normal_step ((4::R)++[4,10]) 2 7
      (by simpa only [List.cons_append] using hState)
      (by decide) (by decide)
    exact hh
  have hSuffix : exitCarry (R++[4,10]).reverse 1=0 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,hR]
  exact terminal16_deficit_reverse_zero_impossible (R++[4,10]) 5
    (by decide) (by simpa only [List.cons_append] using hFive) hSuffix

theorem returning_phase49_seven_four_impossible
    (Q : Nat → List Nat) (R : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hWord : Q 49=7::4::R) (hR : exitCarry R.reverse 0=0) : False := by
  have hState := (returning_phase49_state_two Q hReturn).state49
  exact phase49_seven_four_zero_impossible R
    (by simpa only [hWord] using hState) hR

#print axioms returning_phase49_state_two
#print axioms phase49_seven_four_zero_impossible
#print axioms returning_phase49_seven_four_impossible
end PhaseFortyEightFortyNineStateTwo
end UniformCapLeftTailDynamics
