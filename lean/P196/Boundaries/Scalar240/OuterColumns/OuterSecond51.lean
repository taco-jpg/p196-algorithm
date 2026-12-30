import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowForward
import P196.Boundaries.Scalar240.OuterColumns.OuterThird51
import P196.Boundaries.Scalar240.WidthBounds.WidthFour
import P196.Boundaries.Scalar240.Core.JointPhysical

/-!
At actual phases51,131,211, the second source coefficient determines, and is
determined by, the actual low carry after the first three coefficients.

The accepted Forward51 list and accepted outer-third9 exclusion are reused.
Only their small finite normalization application is checked here. The actual
low inlet remains leftLow t (cut t); no carry or cap-row periodicity is used.
Source-only draft: canonical compilation, replay, and audit are pending.
-/
namespace W20ScalarT240.OuterSecond51
open PrefixWindow45 JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- Filter the existing list; no new prefix census or copied table. -/
private def filteredForward51 : List (List Nat) :=
  (forwardDomain 51).filter (fun Q => decide (Q.getD 2 0 ≠ 9))

private def secondCarryCheck : Bool :=
  filteredForward51.all fun Q =>
    (List.range 2).all fun inlet =>
      decide (Q.getD 1 0 = 4 + 4 * (norm Q inlet).2)

private theorem checked_second_carry : secondCarryCheck = true := by
  decide +kernel

/-- A finite application of the accepted Forward51 domain for either binary
low inlet, after the separately accepted third9 exclusion. -/
theorem second_carry_of_forward51 (Q : List Nat) (inlet : Nat)
    (hQ : Q ∈ forwardDomain 51) (h9 : Q.getD 2 0 ≠ 9)
    (hi : inlet ≤ 1) :
    Q.getD 1 0 = 4 + 4 * (norm Q inlet).2 := by
  have hmem : Q ∈ filteredForward51 := by
    unfold filteredForward51
    apply List.mem_filter.mpr
    refine ⟨hQ, ?_⟩
    simpa only [decide_eq_true_eq] using h9
  have hs := List.all_eq_true.mp checked_second_carry Q hmem
  have hc := List.all_eq_true.mp hs inlet (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hc

/-- The second coefficient is4 or8 according to the SAME actual row's low
carry after three coefficients. Every original offset is kept independent.
The existing caps_width_four theorem supplies the Forward consumer's width. -/
theorem caps_phase51_second_lowCarry
    (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b + 51) []).getD 1 0 =
      4 + 4 * lowCarry (b + 51) (rows.getD (b + 51) []) 3 := by
  let Q := rows.getD (b + 51) []
  have hw4 := caps_width_four width rows hc
  have hw3 : 3 ≤ width := by omega
  have hF := (caps_offset_forward_profile width rows hw4 hc b hb)
    51 (by decide) (by decide)
  change Q.take 3 ∈ forwardDomain 51 at hF
  have h9 : Q.getD 2 0 ≠ 9 := by
    dsimp only [Q]
    rcases hb with rfl | rfl | rfl
    · simpa using OuterThird51.caps_outer_third_ne_nine
        width rows hw3 hc (⟨0, by decide⟩ : Fin 3)
    · simpa using OuterThird51.caps_outer_third_ne_nine
        width rows hw3 hc (⟨1, by decide⟩ : Fin 3)
    · simpa using OuterThird51.caps_outer_third_ne_nine
        width rows hw3 hc (⟨2, by decide⟩ : Fin 3)
  have hp9 : (Q.take 3).getD 2 0 ≠ 9 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2 : Nat) < 3 by decide)] using h9
  have hr := second_carry_of_forward51 (Q.take 3)
    (leftLow (b + 51) (cut (b + 51))) hF hp9 (leftLow_le_one _ _)
  change (Q.take 3).getD 1 0 = 4 + 4 * lowCarry (b + 51) Q 3 at hr
  change Q.getD 1 0 = 4 + 4 * lowCarry (b + 51) Q 3
  simpa only [List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (show (1 : Nat) < 3 by decide)] using hr

#print axioms second_carry_of_forward51
#print axioms caps_phase51_second_lowCarry
end W20ScalarT240.OuterSecond51
