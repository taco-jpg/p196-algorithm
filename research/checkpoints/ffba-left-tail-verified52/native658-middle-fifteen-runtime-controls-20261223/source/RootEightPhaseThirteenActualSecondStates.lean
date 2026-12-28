import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenActualEarlyTrace
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical

/-! Join the actual phase13 witness to the accepted later second-cell
restriction. Small Q19 second coefficients are assigned to the B10
origin; the B12 origin keeps its complete seven-row trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseFifteenNineteenHead PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ActualPhaseThirteenHead13SecondTrace
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧ Q 15=11::B ∧
    (((Q 17).headD 0=4 ∧ B.headD 0=10 ∧ exitCarry B.tail.reverse 1=0) ∨
     ((Q 17).headD 0=9 ∧ B.headD 0=12 ∧ exitCarry B.tail.reverse 1=1)) ∧
    PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    PhaseThirtyOneThirtyEightTrace Q ∧
    PhaseTwentyThreeHeadState ((Q 23).headD 0)
      (exitCarry (Q 23).tail.reverse 1)
      ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
      ((Q 29).headD 0) ∧
    (B.headD 0=12 → PhaseFifteenTwelveOneSecondTrace Q B)

/-- The complete later traces use the same Q as the earlier witness.
No phase12 suffix premise is added. -/
theorem returning_phase13_head13_actual_second_trace
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h19 : (Q 19).headD 0=13) :
    ∃ B, ActualPhaseThirteenHead13SecondTrace Q B := by
  obtain ⟨B,htrace,h15,horigins⟩ := returning_phase13_head13_early_split Q h h19
  have ht19 := htrace.2.2.1
  have h20 := ht19.2.1
  have h21head : (Q 21).headD 0=7 := by
    rcases ht19.2.2 with ⟨h11,_,_⟩|⟨_,_,h7⟩
    · omega
    · exact h7
  have h23 := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have h31 := returning_phase31_thirty_eight_trace Q h
  obtain ⟨h33,_⟩ := phase31_thirty_eight_head_states Q h31
  obtain ⟨_,hs31⟩ := phase31_thirty_eight_first_head_states Q h31 h33
  have h29 := phase29_nine_head_excluded Q h27 hs31
  have hlate := phase21_twenty_nine_correlated_head_states Q
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
    h20 h23 h27 h21head h29
  refine ⟨B,htrace,h15,horigins,h23,h27,h31,hlate,?_⟩
  intro hB12
  have hc : exitCarry B.tail.reverse 1=1 := by
    rcases horigins with ⟨_,h10,_⟩|⟨_,_,hc⟩
    · omega
    · exact hc
  exact (returning_phase15_twelve_one_second_trace Q h (Q 13)
    B htrace hB12 hc hlate).2

theorem actual_phase13_twelve_one_second_lower
    (Q : Nat → List Nat) (B : List Nat)
    (hsecond : PhaseFifteenTwelveOneSecondTrace Q B) :
    3≤(Q 19).tail.headD 0 := by
  have hrows := hsecond.2.2.2.2.1
  simp only [TwelveOneLaterSecondState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hrows
  rcases hrows with ⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩|
    ⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩|
    ⟨ha,_,_,_,_,_,_⟩|⟨ha,_,_,_,_,_,_⟩ <;> omega

/-- Every small second-cell survivor belongs to the actual B10 origin.
The complete joined physical trace remains part of the conclusion. -/
theorem returning_phase13_head13_small_second_origin
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h19 : (Q 19).headD 0=13) (hsmall : (Q 19).tail.headD 0<3) :
    ∃ B, ActualPhaseThirteenHead13SecondTrace Q B ∧
      B.headD 0=10 ∧ exitCarry B.tail.reverse 1=0 ∧
      (Q 17).headD 0=4 := by
  obtain ⟨B,hjoined⟩ := returning_phase13_head13_actual_second_trace Q h h19
  have hc := hjoined
  rcases hc with ⟨_,_,horigins,_,_,_,_,htwelve⟩
  rcases horigins with hten|htwelveRow
  · exact ⟨B,hjoined,hten.2.1,hten.2.2,hten.1⟩
  · have hlower := actual_phase13_twelve_one_second_lower Q B
      (htwelve htwelveRow.2.1)
    omega

#print axioms returning_phase13_head13_actual_second_trace
#print axioms actual_phase13_twelve_one_second_lower
#print axioms returning_phase13_head13_small_second_origin

end UniformCapLeftTailDynamics
