import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowForward
import P196.Boundaries.Scalar240.WidthBounds.WidthFour
import P196.Boundaries.Scalar240.SavedCandidates.SavedFiveCuts
import P196.Boundaries.Scalar240.Core.JointPhysical

/-! The actual low carry after the third phase49 coefficient is zero.
The existing saved forward list and the actual bad-prefix exclusion suffice;
no copied masks, whole-cap witness, or solver state is assumed. -/
namespace W20ScalarT240.PrefixWindow45.SavedFiveCarry
open JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private def lowPortCheck : Bool :=
  (forwardDomain 49).all fun Q =>
    (List.range 2).all fun c =>
      decide (Q ≠ [10,3,10] → (norm Q c).2 = 0)

private theorem checked_low_port : lowPortCheck = true := by
  decide +kernel

private theorem low_port_of_forward (Q : List Nat) (c : Nat)
    (hQ : Q ∈ forwardDomain 49) (hc : c ≤ 1)
    (hbad : Q ≠ [10,3,10]) : (norm Q c).2 = 0 := by
  have hs := List.all_eq_true.mp checked_low_port Q hQ
  have h := List.all_eq_true.mp hs c (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true h) hbad

/-- The three independently indexed phase49 rows have actual low carry zero
after their third coefficient, for the original physical left inlet. -/
theorem caps_phase49_lowCarry_zero (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    lowCarry (b+49) (rows.getD (b+49) []) 3 = 0 := by
  have hF := (caps_offset_forward_profile width rows
    (caps_width_four width rows hc) hc b hb) 49 (by decide) (by decide)
  have hbad := SavedFiveCuts.caps_phase49_bad_excluded_of_caps width rows hc b hb
  unfold lowCarry
  exact low_port_of_forward ((rows.getD (b+49) []).take 3)
    (leftLow (b+49) (cut (b+49))) hF (leftLow_le_one _ _) hbad

theorem caps_lowCarry_zero_at_phase49 (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240)
    (hs : t % 80 = 49) :
    lowCarry t (rows.getD t []) 3 = 0 := by
  let b := 80 * (t / 80)
  have hb : b = 0 ∨ b = 80 ∨ b = 160 := by
    dsimp only [b]
    omega
  have heq : b + t % 80 = t := by
    dsimp only [b]
    exact Nat.div_add_mod t 80
  have he : b+49 = t := by omega
  simpa only [he] using caps_phase49_lowCarry_zero width rows hc b hb

/-- Original width23 C coordinates, distinct from the high-carry H array. -/
def lowId (t k : Nat) : Nat := 16560 + 24*t + k

def LowAssignmentAgrees (rows : List (List Nat))
    (assignment : Nat → Nat) : Prop :=
  ∀ t : Nat, t < 240 → ∀ k : Nat, k ≤ 23 →
    assignment (lowId t k) = lowCarry t (rows.getD t []) k

def allLowCarryCutsB (assignment : Nat → Nat) : Bool :=
  (List.range 240).all fun t =>
    if t % 80 = 49 then decide (assignment (lowId t 3) = 0) else true

/-- Three semantic low-carry equalities. Binary encoding is not asserted. -/
theorem caps_all_lowCarry_cutsB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (ha : LowAssignmentAgrees rows assignment) :
    allLowCarryCutsB assignment = true := by
  unfold allLowCarryCutsB
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t < 240 := List.mem_range.mp ht
  split
  next hs =>
    have hv := caps_lowCarry_zero_at_phase49 23 rows hc t ht' hs
    have he := ha t ht' 3 (by decide)
    simpa only [decide_eq_true_eq, he] using hv
  next hs => rfl

#print axioms caps_phase49_lowCarry_zero
#print axioms caps_lowCarry_zero_at_phase49
#print axioms caps_all_lowCarry_cutsB
end W20ScalarT240.PrefixWindow45.SavedFiveCarry

