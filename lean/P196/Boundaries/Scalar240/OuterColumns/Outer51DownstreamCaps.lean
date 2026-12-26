import P196.Boundaries.Scalar240.OuterColumns.Outer51Downstream
import P196.Boundaries.Scalar240.OuterColumns.OuterThird51

/-!
Actual-cap consequences of the accepted OuterThird51 consumer.
The original capsB premise remains; no extra outer51 or frozen-mask premise
is required. Offset selection uses the three independent actual Fin3 indices.
Source-only wrapper: canonical compilation and replay are separate.
-/
namespace W20ScalarT240.PrefixWindow45.Outer51Downstream
open JointChargeSupport

set_option autoImplicit false
set_option Elab.async false

private theorem caps_outer51_premise
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true) :
    ∀ b : Nat, (b = 0 ∨ b = 80 ∨ b = 160) →
      (rows.getD (b+51) []).getD 2 0 ≠ 9 := by
  have hw4 := caps_width_four width rows hc
  have hw3 : 3 ≤ width := by omega
  intro b hb
  rcases hb with rfl | rfl | rfl
  · simpa using OuterThird51.caps_outer_third_ne_nine
      width rows hw3 hc (⟨0, by decide⟩ : Fin 3)
  · simpa using OuterThird51.caps_outer_third_ne_nine
      width rows hw3 hc (⟨1, by decide⟩ : Fin 3)
  · simpa using OuterThird51.caps_outer_third_ne_nine
      width rows hw3 hc (⟨2, by decide⟩ : Fin 3)

/-- Three complete actual phase50 prefixes are impossible for an accepted cap. -/
theorem caps_phase50_prefix_exclusions
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+50) []).take 3 ≠ [0,13,5] ∧
    (rows.getD (b+50) []).take 3 ≠ [0,13,14] ∧
    (rows.getD (b+50) []).take 3 ≠ [0,17,10] := by
  exact caps_phase50_prefix_exclusions_of_outer51 width rows hc
    (caps_outer51_premise width rows hc) b hb

/-- The third coefficient5 is excluded at actual times50/130/210. -/
theorem caps_phase50_third_ne_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+50) []).getD 2 0 ≠ 5 := by
  exact caps_phase50_third_ne_five_of_outer51 width rows hc
    (caps_outer51_premise width rows hc) b hb

/-- Third2 at49/129/209 requires this same actual row's high suffix carry0.
No exclusion of third2 is asserted. -/
theorem caps_phase49_two_forces_highCarry_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (h2 : (rows.getD (b+49) []).getD 2 0 = 2) :
    highCarry (b+49) (rows.getD (b+49) []) 3 = 0 := by
  exact caps_phase49_two_forces_highCarry_zero_of_outer51 width rows hc
    (caps_outer51_premise width rows hc) b hb h2

#print axioms caps_phase50_prefix_exclusions
#print axioms caps_phase50_third_ne_five
#print axioms caps_phase49_two_forces_highCarry_zero
end W20ScalarT240.PrefixWindow45.Outer51Downstream
