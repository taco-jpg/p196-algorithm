import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenHeads

/-! Continue the SAME physical rows through phases31--38. Every complete
prefix map, bound and actual carry is retained. The earlier existential B
and all preceding traces remain unchanged in the phase12 wrapper. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseEighteenPrefix
open PhaseThirtyTwoPrefix PhaseThirtyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseThirtyOneThirtyEightTrace (Q : Nat → List Nat) : Prop :=
  bounded (Q 31) ∧ exitCarry (Q 31) 0=0 ∧ exitCarry (Q 31).reverse 0=0 ∧
    Q 32=N152CarrySeparation.NeutralRunInverse.aligned (Q 31) 0 0 ∧
    bounded (Q 32) ∧ phase32Prefix (Q 32)=Q 33++[16] ∧
    bounded (Q 33) ∧
    Q 34=N152CarrySeparation.NeutralRunInverse.aligned (Q 33) 0 1 ∧
    exitCarry (Q 33) 0=1 ∧ exitCarry (Q 33).reverse 1=1 ∧
    bounded (Q 34) ∧ phase34Prefix (Q 34)=Q 35++[10] ∧
    bounded (Q 35) ∧
    Q 36=N152CarrySeparation.NeutralRunInverse.aligned (Q 35) 0 1 ∧
    exitCarry (Q 35) 0=1 ∧ exitCarry (Q 35).reverse 1=0 ∧
    bounded (Q 36) ∧ phase18Prefix (Q 36)=Q 37++[4] ∧
    bounded (Q 37) ∧
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 37) 1 0++
      [8+exitCarry (Q 37) 1]=17::Q 38) ∧
    exitCarry (Q 37).reverse 0=0 ∧ Q 37≠[] ∧ (Q 37).headD 0=8 ∧
      exitCarry (Q 37).tail.reverse 0=0

theorem returning_phase31_thirty_eight_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    PhaseThirtyOneThirtyEightTrace Q := by
  have h31 := h 31 (by decide)
  change Accept (leftFrame (tableFrame 31) 0 4 8)
    (Q 31++[4,4]) (Q 32++[8,8]) at h31
  have h31b : bounded (Q 31) := by
    intro x hx
    exact h31.1 x (List.mem_append_left _ hx)
  obtain ⟨hrow32,hc31,hr31⟩ := phase31_four_prefix (Q 31) (Q 32) h31
  have h32 := h 32 (by decide)
  change Accept (leftFrame (tableFrame 32) 0 8 16)
    (Q 32++[8,8]) (Q 33++[16,16]) at h32
  have h32b : bounded (Q 32) := by
    intro x hx
    exact h32.1 x (List.mem_append_left _ hx)
  have hm32 := phase32_eight_prefix (Q 32) (Q 33) h32
  have h33 := h 33 (by decide)
  change Accept (leftFrame (tableFrame 33) 1 7 14)
    (Q 33++[16,16]) (Q 34++[14,14]) at h33
  have h33b : bounded (Q 33) := by
    intro x hx
    exact h33.1 x (List.mem_append_left _ hx)
  obtain ⟨hrow34,hc33,hr33⟩ := phase33_sixteen_prefix (Q 33) (Q 34) h33
  have h34 := h 34 (by decide)
  change Accept (leftFrame (tableFrame 34) 1 5 10)
    (Q 34++[14,14]) (Q 35++[10,10]) at h34
  have h34b : bounded (Q 34) := by
    intro x hx
    exact h34.1 x (List.mem_append_left _ hx)
  have hm34 := phase34_fourteen_prefix (Q 34) (Q 35) h34
  have h35 := h 35 (by decide)
  change Accept (leftFrame (tableFrame 35) 1 1 2)
    (Q 35++[10,10]) (Q 36++[2,2]) at h35
  have h35b : bounded (Q 35) := by
    intro x hx
    exact h35.1 x (List.mem_append_left _ hx)
  obtain ⟨hrow36,hc35,hr35⟩ := phase35_ten_prefix (Q 35) (Q 36) h35
  have h36 := h 36 (by decide)
  change Accept (leftFrame (tableFrame 36) 0 2 4)
    (Q 36++[2,2]) (Q 37++[4,4]) at h36
  have h36b : bounded (Q 36) := by
    intro x hx
    exact h36.1 x (List.mem_append_left _ hx)
  have hm36 := phase36_two_prefix (Q 36) (Q 37) h36
  have h37 := h 37 (by decide)
  change Accept (leftFrame (tableFrame 37) 0 4 8)
    (Q 37++[4,4]) (Q 38++[8,8]) at h37
  have h37b : bounded (Q 37) := by
    intro x hx
    exact h37.1 x (List.mem_append_left _ hx)
  obtain ⟨hm37,hr37,hne37,hhead37,htail37⟩ :=
    phase37_four_prefix (Q 37) (Q 38) h37
  exact ⟨h31b,hc31,hr31,hrow32,h32b,hm32,h33b,hrow34,hc33,hr33,
    h34b,hm34,h35b,hrow36,hc35,hr35,h36b,hm36,h37b,
    hm37,hr37,hne37,hhead37,htail37⟩

theorem returning_phase12_two_thirty_eight_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        PhaseTwentyFiveHeadState ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
          ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0) ∧
        PhaseThirtyOneThirtyEightTrace Q := by
  obtain ⟨hends,B,h16,h19,h23,h27,hheads⟩ :=
    returning_phase12_two_phase25_head_states Q h U hrow12
  exact ⟨hends,B,h16,h19,h23,h27,hheads,
    returning_phase31_thirty_eight_trace Q h⟩

#print axioms returning_phase31_thirty_eight_trace
#print axioms returning_phase12_two_thirty_eight_trace
end UniformCapLeftTailDynamics
