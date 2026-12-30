import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowTable
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowForward

/-! Boolean necessity for the saved forward prefix tables, using the existing
semantic assignment contract and the same original width23 coordinates.
No finite domain, binary allocator, or CNF encoder is defined here. -/
namespace W20ScalarT240.PrefixWindowTable
open PrefixWindow45

set_option autoImplicit false
set_option Elab.async false

def forwardTableB (assignment : Nat → Nat) (t : Nat) : Bool :=
  tableSupportB assignment (coefficientId t) (profileWidth (t % 80))
    (forwardDomain (t % 80))

/-- The stronger retained table is satisfied by the SAME actual row assignment.
The full original t is retained in every coefficient ID. -/
theorem caps_forward_tableB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (hassignment : AssignmentAgrees rows assignment)
    (t : Nat) (ht : t < 240) (hs0 : 45 ≤ t % 80) (hs1 : t % 80 ≤ 53) :
    forwardTableB assignment t = true := by
  have hm := caps_phase_forward_window 23 rows (by omega) hc t ht hs0 hs1
  have hrow := (caps_head_data 23 rows hc t ht).source_length
  have hk : profileWidth (t % 80) ≤ 23 := by
    unfold profileWidth
    split
    · omega
    · split <;> omega
  apply tableSupportB_of_mem assignment (coefficientId t)
    (profileWidth (t % 80)) (forwardDomain (t % 80))
    ((rows.getD t []).take (profileWidth (t % 80))) hm
  · rw [List.length_take, hrow, Nat.min_eq_left hk]
  · intro j hj
    have heq := hassignment t ht j (by omega)
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hj] using heq

def allForwardTablesB (assignment : Nat → Nat) : Bool :=
  (List.range 240).all (fun t =>
    if 45 ≤ t % 80 ∧ t % 80 ≤ 53 then forwardTableB assignment t else true)

/-- All27 original window rows satisfy the retained forward relations. -/
theorem caps_all_forward_tablesB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (hassignment : AssignmentAgrees rows assignment) :
    allForwardTablesB assignment = true := by
  unfold allForwardTablesB
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  split
  next hwindow =>
    exact caps_forward_tableB rows hc assignment hassignment t
      (List.mem_range.mp ht) hwindow.1 hwindow.2
  next hwindow =>
    rfl

#print axioms caps_forward_tableB
#print axioms caps_all_forward_tablesB
end W20ScalarT240.PrefixWindowTable

