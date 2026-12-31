import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNineSameWordPredecessor

/-! The inlet comparison needed by the Q7 excess14 branches.
No existing public comparison was found in the inspected accepted owners.
The application retains the full literal [10] terminal suffix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightCarryBridge

theorem phase8_exit_mono (A : List Nat) (a b : Nat) (hab : a≤b) :
    exitCarry A a≤exitCarry A b := by
  induction A generalizing a b with
  | nil => simpa only [exitCarry] using hab
  | cons x A ih =>
    simpa only [exitCarry] using
      ih ((x+a)/10) ((x+b)/10) (by omega)

theorem phase8_excess_four_positive_zero_impossible
    (A : List Nat)
    (hA : bounded A)
    (hState : Terminal16State (14::(A++[10])) 4)
    (hReverseZero : exitCarry A.reverse 0=1) :
    False := by
  have hMono := phase8_exit_mono A.reverse 0 1 (by decide)
  have hOneBit : exitCarry A.reverse 1≤1 :=
    exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hOne : exitCarry A.reverse 1=1 := by omega
  have hTailBound : bounded (A++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      subst x
      decide
  have hTailReverse : exitCarry (A++[10]).reverse 1=1 := by
    rw [List.reverse_append,exit_append]
    change exitCarry A.reverse 1=1
    exact hOne
  exact terminal16_excess_reverse_impossible (A++[10]) 4
    hState hTailBound hTailReverse

end B581Row107PhaseEightCarryBridge
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightCarryBridge.phase8_exit_mono
#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightCarryBridge.phase8_excess_four_positive_zero_impossible
