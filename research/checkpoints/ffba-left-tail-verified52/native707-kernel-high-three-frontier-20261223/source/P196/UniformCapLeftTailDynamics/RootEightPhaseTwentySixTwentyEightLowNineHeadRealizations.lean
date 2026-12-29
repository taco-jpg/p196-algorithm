import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightLowNineLateStates

/-! Every remaining correlated low-nine source head has a complete local
late-map realization with the same W,Y,R. These witnesses include both
full phase26/28 prefixes, all late ports and Terminal16State Y7.
They do not realize ReturningLeftCap or any earlier-map predecessor.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentySixTwentyEightLowNineSuffix
open PhaseTwentyFourLowNineActualRestriction
open PhaseTwentySixTwentyEightLowNineLateStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightLowNineHeadRealizations

private theorem bounded_of_all (A : List Nat)
    (h : A.all (fun a => decide (a≤18))=true) : bounded A := by
  intro a ha
  exact of_decide_eq_true ((List.all_eq_true.mp h) a ha)

theorem low_three_head_witness_0_11 :
    LowThreeLateState [11,6,4] [9,6,12] [18,13,9] 0 := by
  have hW : bounded [11,6,4] := bounded_of_all [11,6,4] (by decide +kernel)
  have hY : bounded [9,6,12] := bounded_of_all [9,6,12] (by decide +kernel)
  have hR : bounded [18,13,9] := bounded_of_all [18,13,9] (by decide +kernel)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [11,6,4] 0 0=[2,13,8] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [9,6,12] 0 1=[18,13,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [11,6,4] (lowFourInlet 0) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [11,6,4] 0 0)
    rw [hNword]
    exact bounded_of_all [2,13,8] (by decide +kernel)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,6,12] 0 1) := by
    rw [hKword]
    exact bounded_of_all [18,13,5] (by decide +kernel)
  have hCut := phase26_phase28_low_four_complete_suffix
    [11,6,4] [9,6,12] [18,13,9] 0 (by decide) hW hY hN hK
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,
    by decide +kernel,by decide +kernel,hCut⟩

theorem low_three_head_witness_2_10 :
    LowThreeLateState [10,16,8] [9,6,12] [18,13,9] 2 := by
  have hW : bounded [10,16,8] := bounded_of_all [10,16,8] (by decide +kernel)
  have hY : bounded [9,6,12] := bounded_of_all [9,6,12] (by decide +kernel)
  have hR : bounded [18,13,9] := bounded_of_all [18,13,9] (by decide +kernel)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [10,16,8] 1 0=[2,13,17] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [9,6,12] 0 1=[18,13,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [10,16,8] (lowFourInlet 2) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [10,16,8] 1 0)
    rw [hNword]
    exact bounded_of_all [2,13,17] (by decide +kernel)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,6,12] 0 1) := by
    rw [hKword]
    exact bounded_of_all [18,13,5] (by decide +kernel)
  have hCut := phase26_phase28_low_four_complete_suffix
    [10,16,8] [9,6,12] [18,13,9] 2 (by decide) hW hY hN hK
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,
    by decide +kernel,by decide +kernel,hCut⟩

theorem low_three_head_witness_2_14 :
    LowThreeLateState [14,9,16,8] [8,1,4,12] [16,9,11,14] 2 := by
  have hW : bounded [14,9,16,8] := bounded_of_all [14,9,16,8] (by decide +kernel)
  have hY : bounded [8,1,4,12] := bounded_of_all [8,1,4,12] (by decide +kernel)
  have hR : bounded [16,9,11,14] := bounded_of_all [16,9,11,14] (by decide +kernel)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [14,9,16,8] 1 0=[10,0,13,17] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [8,1,4,12] 0 1=[16,2,9,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [14,9,16,8] (lowFourInlet 2) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [14,9,16,8] 1 0)
    rw [hNword]
    exact bounded_of_all [10,0,13,17] (by decide +kernel)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [8,1,4,12] 0 1) := by
    rw [hKword]
    exact bounded_of_all [16,2,9,5] (by decide +kernel)
  have hCut := phase26_phase28_low_four_complete_suffix
    [14,9,16,8] [8,1,4,12] [16,9,11,14] 2 (by decide) hW hY hN hK
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,
    by decide +kernel,by decide +kernel,hCut⟩

theorem low_three_head_witness_2_15 :
    LowThreeLateState [15,6,4] [9,6,12] [18,13,9] 2 := by
  have hW : bounded [15,6,4] := bounded_of_all [15,6,4] (by decide +kernel)
  have hY : bounded [9,6,12] := bounded_of_all [9,6,12] (by decide +kernel)
  have hR : bounded [18,13,9] := bounded_of_all [18,13,9] (by decide +kernel)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [15,6,4] 1 0=[11,13,8] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [9,6,12] 0 1=[18,13,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [15,6,4] (lowFourInlet 2) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [15,6,4] 1 0)
    rw [hNword]
    exact bounded_of_all [11,13,8] (by decide +kernel)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,6,12] 0 1) := by
    rw [hKword]
    exact bounded_of_all [18,13,5] (by decide +kernel)
  have hCut := phase26_phase28_low_four_complete_suffix
    [15,6,4] [9,6,12] [18,13,9] 2 (by decide) hW hY hN hK
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,
    by decide +kernel,by decide +kernel,hCut⟩

theorem low_three_head_witness_3_10 :
    LowThreeLateState [10,6,4] [7,4,12] [14,4,15] 3 := by
  have hW : bounded [10,6,4] := bounded_of_all [10,6,4] (by decide +kernel)
  have hY : bounded [7,4,12] := bounded_of_all [7,4,12] (by decide +kernel)
  have hR : bounded [14,4,15] := bounded_of_all [14,4,15] (by decide +kernel)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [10,6,4] 0 0=[0,13,8] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [7,4,12] 0 1=[14,9,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [10,6,4] (lowFourInlet 3) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [10,6,4] 0 0)
    rw [hNword]
    exact bounded_of_all [0,13,8] (by decide +kernel)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [7,4,12] 0 1) := by
    rw [hKword]
    exact bounded_of_all [14,9,5] (by decide +kernel)
  have hCut := phase26_phase28_low_four_complete_suffix
    [10,6,4] [7,4,12] [14,4,15] 3 (by decide) hW hY hN hK
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,
    by decide +kernel,by decide +kernel,hCut⟩

theorem low_three_head_late_realization
    (k w : Nat) (h : LowThreeHeadRows k w) :
    ∃ W Y R, LowThreeLateState W Y R k ∧ W.headD 0=w := by
  rcases h with ⟨rfl,hw⟩|⟨rfl,hw⟩|⟨rfl,hw⟩
  · rcases hw with rfl|rfl
    · exact ⟨[10,6,4],[7,4,12],[14,4,15],low_three_late_witness_0,rfl⟩
    · exact ⟨[11,6,4],[9,6,12],[18,13,9],low_three_head_witness_0_11,rfl⟩
  · rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨[9,16,8],[7,4,12],[14,4,15],low_three_late_witness_2,rfl⟩
    · exact ⟨[10,16,8],[9,6,12],[18,13,9],low_three_head_witness_2_10,rfl⟩
    · exact ⟨[14,9,16,8],[8,1,4,12],[16,9,11,14],low_three_head_witness_2_14,rfl⟩
    · exact ⟨[15,6,4],[9,6,12],[18,13,9],low_three_head_witness_2_15,rfl⟩
  · rcases hw with rfl|rfl
    · exact ⟨[9,14,8],[6,18,16],[13,12,13],low_three_late_witness_3,rfl⟩
    · exact ⟨[10,6,4],[7,4,12],[14,4,15],low_three_head_witness_3_10,rfl⟩

#print axioms bounded_of_all
#print axioms low_three_head_witness_0_11
#print axioms low_three_head_witness_2_10
#print axioms low_three_head_witness_2_14
#print axioms low_three_head_witness_2_15
#print axioms low_three_head_witness_3_10
#print axioms low_three_head_late_realization
end PhaseTwentySixTwentyEightLowNineHeadRealizations
end UniformCapLeftTailDynamics
