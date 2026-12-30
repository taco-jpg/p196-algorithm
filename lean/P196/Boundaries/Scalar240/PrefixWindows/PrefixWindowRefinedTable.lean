import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowRefined
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowEdgeTable

/-!
Semantic Boolean consumer of the endpoint-filtered temporal relation.
The existing X/H assignments, coordinates, and complete tuple predicate
are reused without changes. This is not a CNF or serializer theorem.
Source-only draft; canonical compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.PrefixWindowRefinedTable
open PrefixWindow45 PrefixWindowRefined PrefixWindowTable JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def refinedTableB (assignment : Nat → Nat) (t : Nat) : Bool :=
  (refinedEdgeTable (t % 80)).any (edgeTupleMatchesB assignment t)

/-- Minimal reuse of PrefixWindowEdgeTable's private actual_prefix_matches.
The original source assignment and actual row length remain explicit. -/
private theorem actual_prefix_matches (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (ha : AssignmentAgrees rows assignment)
    (t k : Nat) (ht : t < 240) (hk : k ≤ 23) :
    tupleMatchesB assignment (coefficientId t) k
      ((rows.getD t []).take k) = true := by
  have hl := (caps_head_data 23 rows hc t ht).source_length
  unfold tupleMatchesB
  rw [Bool.and_eq_true]
  constructor
  · have hlen : ((rows.getD t []).take k).length = k := by
      rw [List.length_take, hl, Nat.min_eq_left hk]
    simpa only [decide_eq_true_eq] using hlen
  · apply List.all_eq_true.mpr
    intro j hj
    have hjk := List.mem_range.mp hj
    have he := ha t ht j (by omega)
    simpa only [decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hjk] using he

private theorem width_le23 (s : Nat) : profileWidth s ≤ 23 := by
  unfold profileWidth
  split
  · decide
  · split <;> decide

/-- One same actual filtered triple witnesses every Boolean tuple field. -/
theorem caps_refined_tableB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (ha : AssignmentAgrees rows assignment)
    (hh : InwardAssignmentAgrees rows assignment)
    (t : Nat) (ht : t < 240) (hs0 : 45 ≤ t % 80) (hs1 : t % 80 ≤ 52) :
    refinedTableB assignment t = true := by
  let b := 80 * (t / 80)
  have hb : b = 0 ∨ b = 80 ∨ b = 160 := by
    dsimp only [b]
    omega
  have heq : b + t % 80 = t := by
    dsimp only [b]
    exact Nat.div_add_mod t 80
  have ht1 : t+1 < 240 := by omega
  have hk := width_le23 (t % 80)
  have hz : profileWidth (t % 80) - advance (t % 80) ≤ 23 := by omega
  have hm := caps_refined_edge_mem 23 rows hc b hb
    (t % 80) hs0 hs1
  have hmem :
      (((rows.getD t []).take (profileWidth (t % 80))),
       highCarry t (rows.getD t []) (profileWidth (t % 80)),
       ((rows.getD (t+1) []).take
         (profileWidth (t % 80) - advance (t % 80)))) ∈
        refinedEdgeTable (t % 80) := by
    simpa only [← Nat.add_assoc, heq] using hm
  unfold refinedTableB
  apply List.any_eq_true.mpr
  refine ⟨_, hmem, ?_⟩
  change (tupleMatchesB assignment (coefficientId t) (profileWidth (t % 80))
      ((rows.getD t []).take (profileWidth (t % 80))) &&
    decide (assignment (inwardId t (profileWidth (t % 80))) =
      highCarry t (rows.getD t []) (profileWidth (t % 80))) &&
    tupleMatchesB assignment (coefficientId (t+1))
      (profileWidth (t % 80) - advance (t % 80))
      ((rows.getD (t+1) []).take
        (profileWidth (t % 80) - advance (t % 80)))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨actual_prefix_matches rows hc assignment ha t _ ht hk, hh t ht _ hk⟩,
    actual_prefix_matches rows hc assignment ha (t+1) _ ht1 hz⟩

def allRefinedTablesB (assignment : Nat → Nat) : Bool :=
  (List.range 240).all (fun t =>
    if 45 ≤ t % 80 ∧ t % 80 ≤ 52 then refinedTableB assignment t else true)

theorem caps_all_refined_tablesB (rows : List (List Nat))
    (hc : capsB 23 rows = true) (assignment : Nat → Nat)
    (ha : AssignmentAgrees rows assignment)
    (hh : InwardAssignmentAgrees rows assignment) :
    allRefinedTablesB assignment = true := by
  unfold allRefinedTablesB
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  split
  next hs =>
    exact caps_refined_tableB rows hc assignment ha hh t
      (List.mem_range.mp ht) hs.1 hs.2
  next hs => rfl

#print axioms caps_refined_tableB
#print axioms caps_all_refined_tablesB
end W20ScalarT240.PrefixWindowRefinedTable
