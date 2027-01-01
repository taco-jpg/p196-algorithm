import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLateRecurrence

/-! The original full-tail seventeen recurrence has zero third reflected
carry. The excluded positive row is tied to the same phase61 tail and its
terminal state eight; the complete input carrier and four remaining
correlated head rows are retained. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyFiveTwelveForced PhaseFiftyThreeSeventeenFollowingPositive
open PhaseFiftyThreeSeventeenLateRecurrence
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenFourRowRecurrence

theorem phase53_seventeen_recurrence_third_zero
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (delta eps rho : Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K delta eps rho) :
    rho=0 := by
  by_cases hZero : rho=0
  · exact hZero
  · have hOne : rho=1 := by
      have hh := h.third_bit
      omega
    obtain ⟨hDelta,hEps⟩ := h.positive_third_correlation hOne
    have h61 : Q 61=18::K := by
      simpa only [hDelta,hEps,hOne,Nat.reduceMul,Nat.reduceAdd] using h.phase61
    have hState : Terminal16State (K++[10]) 8 := by
      simpa only [hDelta,hEps,hOne,Nat.reduceMul,Nat.reduceAdd] using h.final_state
    exact False.elim
      (phase61_eighteen_state_eight_impossible Q h.earlier.returning K h61 hState)

#print axioms phase53_seventeen_recurrence_third_zero

theorem phase53_seventeen_four_row_recurrence
    (Q : Nat → List Nat) (C : List Nat)
    (h : SeventeenFollowingPositiveData Q C) :
    ∃ D E F K delta eps,
      SeventeenLateRecurrenceData Q C D E F K delta eps 0 ∧
      ((Q 61).headD 0=11 ∨ (Q 61).headD 0=13 ∨
       (Q 61).headD 0=15 ∨ (Q 61).headD 0=17) := by
  obtain ⟨D,E,F,K,delta,eps,rho,hLate⟩ :=
    phase53_seventeen_positive_late_recurrence Q C h
  have hZero := phase53_seventeen_recurrence_third_zero Q C D E F K delta eps rho hLate
  subst rho
  have hDelta := hLate.first_bit
  have hEps := hLate.second_bit
  have hHead : (Q 61).headD 0=11+4*delta+2*eps := by
    simpa only [List.headD_cons,Nat.add_zero]
      using congrArg (fun W : List Nat => W.headD 0) hLate.phase61
  have hCases := hLate.head_cases
  refine ⟨D,E,F,K,delta,eps,hLate,?_⟩
  omega

#print axioms phase53_seventeen_four_row_recurrence
end PhaseFiftyThreeSeventeenFourRowRecurrence
end UniformCapLeftTailDynamics
