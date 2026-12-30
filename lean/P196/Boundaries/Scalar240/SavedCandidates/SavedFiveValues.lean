import P196.Boundaries.Scalar240.SavedCandidates.SavedFiveCuts
import P196.Boundaries.Scalar240.SavedCandidates.SavedFiveThreeCuts
import P196.Boundaries.Scalar240.SavedCandidates.SavedFivePhase53
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowTable

/-! Single-coefficient consequences of the actual tuple exclusions.
The same semantic source assignment is retained; no CNF encoding is asserted. -/
namespace W20ScalarT240.PrefixWindow45.SavedFiveValues
open W20ScalarT240.PrefixWindowTable
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private def forcesTuple (s j value : Nat) (bad : List Nat) : Bool :=
  (forwardDomain s).all fun Q => decide (Q.getD j 0 = value → Q = bad)

private theorem reject_value (s j value : Nat) (bad Q : List Nat)
    (hcheck : forcesTuple s j value bad = true)
    (hQ : Q ∈ forwardDomain s) (hbad : Q ≠ bad) : Q.getD j 0 ≠ value := by
  intro hx
  have hb := List.all_eq_true.mp hcheck Q hQ
  exact hbad ((of_decide_eq_true hb) hx)

private theorem rule0 : forcesTuple 49 2 10 [10,3,10] = true := by decide +kernel
private theorem rule1 : forcesTuple 50 2 1 [0,8,1] = true := by decide +kernel
private theorem rule2 : forcesTuple 52 2 1 [13,17,1] = true := by decide +kernel
private theorem rule3 : forcesTuple 52 2 5 [13,17,5] = true := by decide +kernel
private theorem rule4 : forcesTuple 53 1 18 [12,18] = true := by decide +kernel

/-- Five coefficient values are impossible at each independent actual offset. -/
theorem caps_coefficient_exclusions (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) :
    (rows.getD (b+49) []).getD 2 0 ≠ 10 ∧
    (rows.getD (b+50) []).getD 2 0 ≠ 1 ∧
    (rows.getD (b+52) []).getD 2 0 ≠ 1 ∧
    (rows.getD (b+52) []).getD 2 0 ≠ 5 ∧
    (rows.getD (b+53) []).getD 1 0 ≠ 18 := by
  have hf := caps_offset_forward_profile width rows (caps_width_four width rows hc) hc b hb
  have h0 := reject_value 49 2 10 [10,3,10]
    ((rows.getD (b+49) []).take 3) rule0
    (hf 49 (by decide) (by decide)) (SavedFiveCuts.caps_phase49_bad_excluded_of_caps width rows hc b hb)
  have v0 : (rows.getD (b+49) []).getD 2 0 ≠ 10 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2:Nat) < 3 by decide)] using h0
  have h1 := reject_value 50 2 1 [0,8,1]
    ((rows.getD (b+50) []).take 3) rule1
    (hf 50 (by decide) (by decide)) (SavedFiveCuts.caps_phase50_bad_excluded_of_caps width rows hc b hb)
  have v1 : (rows.getD (b+50) []).getD 2 0 ≠ 1 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2:Nat) < 3 by decide)] using h1
  have h2 := reject_value 52 2 1 [13,17,1]
    ((rows.getD (b+52) []).take 3) rule2
    (hf 52 (by decide) (by decide)) ((SavedFiveThreeCuts.caps_phase52_three_bad_excluded_of_caps width rows hc b hb).2.1)
  have v2 : (rows.getD (b+52) []).getD 2 0 ≠ 1 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2:Nat) < 3 by decide)] using h2
  have h3 := reject_value 52 2 5 [13,17,5]
    ((rows.getD (b+52) []).take 3) rule3
    (hf 52 (by decide) (by decide)) ((SavedFiveThreeCuts.caps_phase52_three_bad_excluded_of_caps width rows hc b hb).2.2)
  have v3 : (rows.getD (b+52) []).getD 2 0 ≠ 5 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (2:Nat) < 3 by decide)] using h3
  have h4 := reject_value 53 1 18 [12,18]
    ((rows.getD (b+53) []).take 2) rule4
    (hf 53 (by decide) (by decide)) (SavedFivePhase53.caps_phase53_bad_excluded_of_caps width rows hc b hb)
  have v4 : (rows.getD (b+53) []).getD 1 0 ≠ 18 := by
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show (1:Nat) < 2 by decide)] using h4
  exact ⟨v0,v1,v2,v3,v4⟩

def coefficientCutsB (assignment : Nat → Nat) (t : Nat) : Bool :=
  if t % 80 = 49 then decide (assignment (coefficientId t 2) ≠ 10)
  else if t % 80 = 50 then decide (assignment (coefficientId t 2) ≠ 1)
  else if t % 80 = 52 then decide
    (assignment (coefficientId t 2) ≠ 1 ∧ assignment (coefficientId t 2) ≠ 5)
  else if t % 80 = 53 then decide (assignment (coefficientId t 1) ≠ 18)
  else true

theorem caps_coefficient_cutsB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (ha : AssignmentAgrees rows assignment) (t : Nat) (ht : t < 240) :
    coefficientCutsB assignment t = true := by
  let b := 80 * (t / 80)
  have hb : b = 0 ∨ b = 80 ∨ b = 160 := by
    dsimp only [b]
    omega
  have heq : b + t % 80 = t := by
    dsimp only [b]
    exact Nat.div_add_mod t 80
  have h := caps_coefficient_exclusions 23 rows hc b hb
  have h2 := ha t ht 2 (by decide)
  have h1 := ha t ht 1 (by decide)
  by_cases h49 : t % 80 = 49
  · have he : b+49=t := by omega
    have hv := h.1
    rw [he] at hv
    simpa only [coefficientCutsB, if_pos h49,
      decide_eq_true_eq, h2] using hv
  by_cases h50 : t % 80 = 50
  · have he : b+50=t := by omega
    have hv := h.2.1
    rw [he] at hv
    simpa only [coefficientCutsB, if_neg h49, if_pos h50,
      decide_eq_true_eq, h2] using hv
  by_cases h52 : t % 80 = 52
  · have he : b+52=t := by omega
    have hv := And.intro h.2.2.1 h.2.2.2.1
    rw [he] at hv
    simpa only [coefficientCutsB, if_neg h49, if_neg h50, if_pos h52,
      decide_eq_true_eq, h2] using hv
  by_cases h53 : t % 80 = 53
  · have he : b+53=t := by omega
    have hv := h.2.2.2.2
    rw [he] at hv
    simpa only [coefficientCutsB, if_neg h49, if_neg h50, if_neg h52, if_pos h53,
      decide_eq_true_eq, h1] using hv
  simp only [coefficientCutsB, if_neg h49, if_neg h50, if_neg h52, if_neg h53]

def allCoefficientCutsB (assignment : Nat → Nat) : Bool :=
  (List.range 240).all (coefficientCutsB assignment)

theorem caps_all_coefficient_cutsB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (ha : AssignmentAgrees rows assignment) :
    allCoefficientCutsB assignment = true := by
  unfold allCoefficientCutsB
  apply List.all_eq_true.mpr
  intro t ht
  exact caps_coefficient_cutsB rows hc assignment ha t (List.mem_range.mp ht)

#print axioms caps_coefficient_exclusions
#print axioms caps_coefficient_cutsB
#print axioms caps_all_coefficient_cutsB
end W20ScalarT240.PrefixWindow45.SavedFiveValues

