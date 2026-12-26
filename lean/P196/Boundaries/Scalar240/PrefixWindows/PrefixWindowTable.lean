import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowProfileNoWidth

/-! Necessary Boolean table membership for the original width23 coefficient
coordinates. This module does not formalize binary allocation or CNF emission.
The pending physical profile remains the mathematical input. -/
namespace W20ScalarT240.PrefixWindowTable
open PrefixWindow45

set_option autoImplicit false
set_option Elab.async false

/-- Original semantic coefficient IDs: all240 rows are allocated first. -/
def coefficientId (t j : Nat) : Nat := 23 * t + j

/-- Different original row/column positions have different semantic IDs. -/
theorem coefficientId_injective (t u j k : Nat) (hj : j < 23) (hk : k < 23)
    (heq : coefficientId t j = coefficientId u k) : t = u ∧ j = k := by
  unfold coefficientId at heq
  omega

theorem coefficientId_lt5520 (t j : Nat) (ht : t < 240) (hj : j < 23) :
    coefficientId t j < 5520 := by
  unfold coefficientId
  omega

/-- The semantic assignment reads the same original cap row and position. -/
def AssignmentAgrees (rows : List (List Nat)) (assignment : Nat → Nat) : Prop :=
  ∀ t : Nat, t < 240 → ∀ j : Nat, j < 23 →
    assignment (coefficientId t j) = (rows.getD t []).getD j 0

/-- A tuple must have exactly the observed length and match every coordinate. -/
def tupleMatchesB (assignment coordinates : Nat → Nat) (k : Nat)
    (tuple : List Nat) : Bool :=
  decide (tuple.length = k) &&
    (List.range k).all
      (fun j => decide (assignment (coordinates j) = tuple.getD j 0))

def tableSupportB (assignment coordinates : Nat → Nat) (k : Nat)
    (table : List (List Nat)) : Bool :=
  table.any (tupleMatchesB assignment coordinates k)

/-- One actual tuple is sufficient to satisfy its Boolean support relation. -/
theorem tableSupportB_of_mem (assignment coordinates : Nat → Nat) (k : Nat)
    (table : List (List Nat)) (tuple : List Nat)
    (hmem : tuple ∈ table) (hlen : tuple.length = k)
    (hvalues : ∀ j : Nat, j < k →
      assignment (coordinates j) = tuple.getD j 0) :
    tableSupportB assignment coordinates k table = true := by
  unfold tableSupportB
  apply List.any_eq_true.mpr
  refine ⟨tuple, hmem, ?_⟩
  unfold tupleMatchesB
  rw [Bool.and_eq_true]
  constructor
  · simpa only [decide_eq_true_eq] using hlen
  · apply List.all_eq_true.mpr
    intro j hj
    simpa only [decide_eq_true_eq] using hvalues j (List.mem_range.mp hj)

def profileTableB (assignment : Nat → Nat) (t : Nat) : Bool :=
  tableSupportB assignment (coefficientId t) (profileWidth (t % 80))
    (profileDomain (t % 80))

private theorem observed_width_le (s : Nat) : profileWidth s ≤ 23 := by
  unfold profileWidth
  split
  · decide
  · split <;> decide

/-- Every original window row satisfies its Boolean table under the explicit
semantic-coordinate binding. The actual row ID is never reduced modulo80. -/
theorem caps_profile_tableB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (hassignment : AssignmentAgrees rows assignment)
    (t : Nat) (ht : t < 240) (hs0 : 45 ≤ t % 80) (hs1 : t % 80 ≤ 53) :
    profileTableB assignment t = true := by
  have hm := caps_phase_window_of_caps 23 rows hc t ht hs0 hs1
  have hrow := (caps_head_data 23 rows hc t ht).source_length
  have hk := observed_width_le (t % 80)
  apply tableSupportB_of_mem assignment (coefficientId t)
    (profileWidth (t % 80)) (profileDomain (t % 80))
    ((rows.getD t []).take (profileWidth (t % 80))) hm
  · rw [List.length_take, hrow, Nat.min_eq_left hk]
  · intro j hj
    have heq := hassignment t ht j (by omega)
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hj] using heq

/-- All27 positions are checked with their distinct original row IDs. -/
def allProfileTablesB (assignment : Nat → Nat) : Bool :=
  (List.range 240).all (fun t =>
    if 45 ≤ t % 80 ∧ t % 80 ≤ 53 then profileTableB assignment t else true)

theorem caps_all_profile_tablesB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (hassignment : AssignmentAgrees rows assignment) :
    allProfileTablesB assignment = true := by
  unfold allProfileTablesB
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  split
  next hwindow =>
    exact caps_profile_tableB rows hc assignment hassignment t
      (List.mem_range.mp ht) hwindow.1 hwindow.2
  next hwindow =>
    rfl

#print axioms coefficientId_injective
#print axioms coefficientId_lt5520
#print axioms tableSupportB_of_mem
#print axioms caps_profile_tableB
#print axioms caps_all_profile_tablesB
end W20ScalarT240.PrefixWindowTable

