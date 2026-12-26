import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineFiftyTwoHeadRows

/-! The actual phase49 head7/second9 branch is impossible for every
returning left cap. Both complete universal producers are retained.
The obstruction is reused unchanged; no physical K2/K3/K7 premise is added. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyNineFiftyTwoHeadRows
open PhaseFortyThreeTwoSameJ PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty PhaseFortyNineSevenNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyNineSevenNineUniversal

private theorem seven_head_actual_rows
    (q b c k e : Nat) (h : FortyNineFiftyTwoRows 7 q b c k e) :
    q=0 ∧ b=15 ∧ c=7 ∧ k=1 ∧ e=15 := by
  rcases h with h | h | h | h
  · omega
  · omega
  · omega
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

private theorem nine_head_zero_following
    (T : List Nat) (hHead : T.headD 0=9)
    (hZero : exitCarry T.reverse 0=0) :
    exitCarry T.tail.reverse 0=0 := by
  cases T with
  | nil =>
      change 0=9 at hHead
      omega
  | cons a R =>
      change a=9 at hHead
      subst a
      have hQuot : (9+exitCarry R.reverse 0)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hZero
      change exitCarry R.reverse 0=0
      omega

/-- These are the SAME actual records from the universal producers.
The full terminal16/10 maps remain inside the reused common-suffix record. -/
theorem actual_seven_nine_records_impossible
    (Q : Nat → List Nat)
    (h4952 : FortyNineFiftyTwoTrace Q)
    (h5153 : FiftyOneFiftyThreeTrace Q)
    (h5455 : FiftyFourFiftyFiveTrace Q)
    (hRows60 : FiftySixSixtyHeadRows Q)
    (h7 : (Q 49).headD 0=7)
    (h9 : (Q 49).tail.headD 0=9) : False := by
  have hHeads : exitCarry (Q 49).tail.reverse 0=0 ∧
      (Q 50).headD 0=15 ∧ (Q 51).headD 0=7 ∧
      exitCarry (Q 51).tail.reverse 1=1 ∧ (Q 52).headD 0=15 := by
    apply seven_head_actual_rows
    simpa only [h7] using h4952.2
  have hFollowing : exitCarry (Q 49).tail.tail.reverse 0=0 :=
    nine_head_zero_following (Q 49).tail h9 hHeads.1
  have hSame : TwoSameJWords Q :=
    phase49_nine_same_j_complete Q h4952.1 h5153
      h7 hHeads.2.1 hHeads.2.2.1 hHeads.2.2.2.1 h9 hFollowing
  have hFiftyFive := two_same_j_fiftyfive_sources Q hSame h5455
  have hSixty := two_fiftyfive_sixty_sources Q hFiftyFive.2 hRows60
  exact nine_sixty_words_impossible Q hSame hSixty.2 h5455 hRows60

/-- The two complete universal traces are literal first conjuncts.
The conclusion has no physical K2/K3/K7 branch premise. -/
theorem returning_phase49_seven_nine_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    (Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q) ∧
    (Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q) ∧
    ((Q 49).headD 0=7 → (Q 49).tail.headD 0≠9) := by
  have hEarly := returning_phase49_fiftytwo_head_rows Q h
  have hLate := returning_phase56_sixty_head_rows Q h
  refine ⟨hEarly,hLate,?_⟩
  intro h7 h9
  exact actual_seven_nine_records_impossible Q hEarly.2.2.2
    hEarly.2.2.1 hLate.2.2.2.1 hLate.2.2.2.2.2 h7 h9

#print axioms actual_seven_nine_records_impossible
#print axioms returning_phase49_seven_nine_exclusion

end PhaseFortyNineSevenNineUniversal
end UniformCapLeftTailDynamics

