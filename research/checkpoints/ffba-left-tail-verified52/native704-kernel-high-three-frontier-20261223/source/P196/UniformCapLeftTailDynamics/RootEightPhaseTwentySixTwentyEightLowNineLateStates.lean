import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourLowNineActualRestriction

/-! Coupled late-state witnesses for the three surviving low-nine arms.
These are complete phase26/28 word witnesses, not physical returns.
The actual embedding retains the entire previous return and proves
the short source-length bound without a finite census.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentySixTwentyEightLowNineSuffix
open PhaseTwentySixTwentyEightLowNineActual
open PhaseTwentyFourLowNineActualRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightLowNineLateStates

abbrev LowThreeLateState (W Y R : List Nat) (k : Nat) : Prop :=
  LowThreeHeadRows k (W.headD 0) ∧
  bounded W ∧ bounded Y ∧ bounded R ∧
  bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0) ∧
  bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
  exitCarry W (lowFourInlet k)=0 ∧ exitCarry Y 0=1 ∧ exitCarry R 1=1 ∧
  LowFourCompleteSuffix W Y R k

private theorem bounded_three (a b c : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) : bounded [a,b,c] := by
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

theorem source_ports_length_two
    (W : List Nat) (i : Nat)
    (hf : exitCarry W i=0) (hr : exitCarry W.reverse 0=1) :
    2≤W.length := by
  cases W with
  | nil =>
    have hh : (0:Nat)=1 := hr
    omega
  | cons w T =>
    cases T with
    | nil =>
      have h0 : (w+i)/10=0 := hf
      have h1 : w/10=1 := by
        simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
          exitCarry,Nat.add_zero] using hr
      omega
    | cons a A =>
      simp only [List.length_cons]
      omega

theorem low_three_late_witness_0 :
    LowThreeLateState [10,6,4] [7,4,12] [14,4,15] 0 := by
  have hW : bounded [10,6,4] := bounded_three 10 6 4 (by decide) (by decide) (by decide)
  have hY : bounded [7,4,12] := bounded_three 7 4 12 (by decide) (by decide) (by decide)
  have hR : bounded [14,4,15] := bounded_three 14 4 15 (by decide) (by decide) (by decide)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [10,6,4] 0 0=[0,13,8] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [7,4,12] 0 1=[14,9,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [10,6,4] (lowFourInlet 0) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [10,6,4] 0 0)
    rw [hNword]
    exact bounded_three 0 13 8 (by decide) (by decide) (by decide)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [7,4,12] 0 1) := by
    rw [hKword]
    exact bounded_three 14 9 5 (by decide) (by decide) (by decide)
  have hCut : LowFourCompleteSuffix [10,6,4] [7,4,12] [14,4,15] 0 :=
    phase26_phase28_low_four_complete_suffix [10,6,4] [7,4,12] [14,4,15] 0
      (by decide) hW hY hN hK (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,by decide +kernel,
    by decide +kernel,hCut⟩

theorem low_three_late_witness_2 :
    LowThreeLateState [9,16,8] [7,4,12] [14,4,15] 2 := by
  have hW : bounded [9,16,8] := bounded_three 9 16 8 (by decide) (by decide) (by decide)
  have hY : bounded [7,4,12] := bounded_three 7 4 12 (by decide) (by decide) (by decide)
  have hR : bounded [14,4,15] := bounded_three 14 4 15 (by decide) (by decide) (by decide)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [9,16,8] 1 0=[0,13,17] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [7,4,12] 0 1=[14,9,5] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,16,8] (lowFourInlet 2) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,16,8] 1 0)
    rw [hNword]
    exact bounded_three 0 13 17 (by decide) (by decide) (by decide)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [7,4,12] 0 1) := by
    rw [hKword]
    exact bounded_three 14 9 5 (by decide) (by decide) (by decide)
  have hCut : LowFourCompleteSuffix [9,16,8] [7,4,12] [14,4,15] 2 :=
    phase26_phase28_low_four_complete_suffix [9,16,8] [7,4,12] [14,4,15] 2
      (by decide) hW hY hN hK (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,by decide +kernel,
    by decide +kernel,hCut⟩

theorem low_three_late_witness_3 :
    LowThreeLateState [9,14,8] [6,18,16] [13,12,13] 3 := by
  have hW : bounded [9,14,8] := bounded_three 9 14 8 (by decide) (by decide) (by decide)
  have hY : bounded [6,18,16] := bounded_three 6 18 16 (by decide) (by decide) (by decide)
  have hR : bounded [13,12,13] := bounded_three 13 12 13 (by decide) (by decide) (by decide)
  have hNword : N152CarrySeparation.NeutralRunInverse.aligned [9,14,8] 0 0=[9,8,17] := by decide +kernel
  have hKword : N152CarrySeparation.NeutralRunInverse.aligned [6,18,16] 0 1=[13,17,14] := by decide +kernel
  have hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,14,8] (lowFourInlet 3) 0) := by
    change bounded (N152CarrySeparation.NeutralRunInverse.aligned [9,14,8] 0 0)
    rw [hNword]
    exact bounded_three 9 8 17 (by decide) (by decide) (by decide)
  have hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned [6,18,16] 0 1) := by
    rw [hKword]
    exact bounded_three 13 17 14 (by decide) (by decide) (by decide)
  have hCut : LowFourCompleteSuffix [9,14,8] [6,18,16] [13,12,13] 3 :=
    phase26_phase28_low_four_complete_suffix [9,14,8] [6,18,16] [13,12,13] 3
      (by decide) hW hY hN hK (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,hW,hY,hR,hN,hK,by decide +kernel,by decide +kernel,
    by decide +kernel,hCut⟩

abbrev LowThreeActualWholeReturn (Q : Nat → List Nat) (R : List Nat) : Prop :=
  LowFourActualWholeResult Q R ∧
      ∃ k W Y, LowFourIndex k ∧ k≠1 ∧
        W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        Q 25=lowFourPrefix k++W ∧ Q 27=[5,11,10,15,1,6,6,9]++Y ∧
        bounded W ∧ bounded Y ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0) ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) ∧
        exitCarry W (lowFourInlet k)=0 ∧ exitCarry Y 0=1 ∧
        LowFourCompleteSuffix W Y R k ∧
        LowThreeHeadRows k (W.headD 0) ∧
        LowThreeCompleteWords (Q 25) (Q 27) W Y

theorem returning_head_seven_three_complete_late_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7) :
    LowThreeActualWholeReturn Q R ∧
      ∃ k W Y, W=(Q 25).drop 8 ∧ Y=(Q 27).drop 8 ∧
        Q 25=lowFourPrefix k++W ∧ Q 27=[5,11,10,15,1,6,6,9]++Y ∧
        LowThreeLateState W Y R k ∧
        2≤W.length ∧ 2≤Y.length ∧ 2≤R.length := by
  have hWhole : LowThreeActualWholeReturn Q R :=
    returning_head_seven_three_low_complete_words Q h R h29 h7
  refine ⟨hWhole,?_⟩
  obtain ⟨k,W,Y,hk,hk1,hWdef,hYdef,hX,hT,hW,hY,hN,hK,hWf,hYf,hCut,hHeads,hWords⟩ :=
    hWhole.2
  have hTrace := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  obtain ⟨_,_,_,_,_,_,_,hQ29,_,hQ29f,_⟩ := hTrace
  have hR : bounded R := by
    intro a ha
    apply hQ29 a
    rw [h29]
    exact List.mem_append_right _ ha
  have hRf : exitCarry R 1=1 := by
    simpa only [h29,highThreeTargetPrefix,List.cons_append,List.nil_append,
      exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hQ29f
  have hParts := hCut
  obtain ⟨_,_,_,_,_,_,hWY,hYR,_,_,hPhase26,_,_⟩ := hParts
  have hWr : exitCarry W.reverse 0=1 := by
    have hr := hPhase26.1
    rcases hHeads with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simpa only [lowFourReverse] using hr
  have hW2 := source_ports_length_two W (lowFourInlet k) hWf hWr
  have hY2 : 2≤Y.length := by simpa only [hWY] using hW2
  have hR2 : 2≤R.length := by simpa only [hYR] using hY2
  exact ⟨k,W,Y,hWdef,hYdef,hX,hT,
    ⟨hHeads,hW,hY,hR,hN,hK,hWf,hYf,hRf,hCut⟩,hW2,hY2,hR2⟩

#print axioms bounded_three
#print axioms source_ports_length_two
#print axioms low_three_late_witness_0
#print axioms low_three_late_witness_2
#print axioms low_three_late_witness_3
#print axioms returning_head_seven_three_complete_late_states
end PhaseTwentySixTwentyEightLowNineLateStates
end UniformCapLeftTailDynamics
