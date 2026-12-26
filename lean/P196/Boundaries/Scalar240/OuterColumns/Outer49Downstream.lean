import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowForward
import P196.Boundaries.Scalar240.WidthBounds.WidthFour
import P196.Boundaries.Scalar240.OuterColumns.OuterThird49

/-!
Project the accepted actual-cap phase49 prefix exclusion through the existing
Forward49 domain. The eight-edge argument remains in OuterThird49 and is
reused directly. No new prefix census, mask premise, or row period is added.
Source-only candidate: canonical compilation, replay, and audit are separate.
-/
namespace W20ScalarT240.PrefixWindow45.Outer49Downstream

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private def phase49ThirdTwoCheck : Bool :=
  (forwardDomain 49).all fun Q =>
    decide (Q.getD 2 0 = 2 → Q = [10,6,2])

private theorem checked_phase49_third_two : phase49ThirdTwoCheck = true := by
  decide +kernel

/-- For an original accepted cap, the outer third coefficient cannot be2
at any of the three independently indexed phase49 rows. -/
theorem caps_phase49_third_ne_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+49) []).getD 2 0 ≠ 2 := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3 ≤ width := by omega
  have hF := (caps_offset_forward_profile width rows hw4 hc b hb)
    49 (by decide) (by decide)
  have hbad : (rows.getD (b+49) []).take 3 ≠ [10,6,2] := by
    rcases hb with rfl | rfl | rfl
    · simpa using OuterThird49.caps_phase49_prefix_ne_10_6_2
        width rows hw3 hc (⟨0, by decide⟩ : Fin 3)
    · simpa using OuterThird49.caps_phase49_prefix_ne_10_6_2
        width rows hw3 hc (⟨1, by decide⟩ : Fin 3)
    · simpa using OuterThird49.caps_phase49_prefix_ne_10_6_2
        width rows hw3 hc (⟨2, by decide⟩ : Fin 3)
  intro hv
  have hv' : ((rows.getD (b+49) []).take 3).getD 2 0 = 2 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using hv
  have h := List.all_eq_true.mp checked_phase49_third_two
    ((rows.getD (b+49) []).take 3) hF
  exact hbad ((of_decide_eq_true h) hv')

#print axioms caps_phase49_third_ne_two
end W20ScalarT240.PrefixWindow45.Outer49Downstream
