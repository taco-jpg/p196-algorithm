import P196.Boundaries.Seam152.CarryCoordinates.HighCarries

/-! Affine head/high consequences of the frozen actual moving-cut triples.
Only projections of the existing allowed lists are taken; no local arithmetic
table, checker reduction, transport, or numerical query is repeated. -/
namespace N152HeadHighCouplings

open MovingWall N152Audit N152CarryCoordinates N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem phase22_family (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) (j : Fin 2) :
    coefficientAt Q (22 + 76 * j.val) (leftColumn (22 + 76 * j.val)) =
      6 + 9 * highAt Q (22 + 76 * j.val) (leftColumn (22 + 76 * j.val)) := by
  have hc : (leftCuts ⟨2, by decide⟩).allowed.all
      (fun p => decide (p.1 = 6 + 9 * p.2.2)) = true := by decide +kernel
  have hp := high_triple_all_laps Q hQ hE ⟨2, by decide⟩ j
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hp)

private theorem phase30_family (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) (j : Fin 2) :
    coefficientAt Q (30 + 76 * j.val) (leftColumn (30 + 76 * j.val)) =
      9 * highAt Q (30 + 76 * j.val) (leftColumn (30 + 76 * j.val)) ∧
    highAt Q (30 + 76 * j.val) (leftColumn (30 + 76 * j.val)) ≤
      highAt Q (30 + 76 * j.val) (leftColumn (30 + 76 * j.val) + 1) := by
  have hc : (leftCuts ⟨3, by decide⟩).allowed.all
      (fun p => decide (p.1 = 9 * p.2.2 ∧ p.2.2 ≤ p.2.1)) = true := by decide +kernel
  have hp := high_triple_all_laps Q hQ hE ⟨3, by decide⟩ j
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hp)

def headHighRows : List (Nat × Nat × Nat) :=
  [(22,24,6), (98,34,6), (30,25,0), (106,35,0)]

def highOrderRows : List (Nat × Nat) := [(30,25), (106,35)]

/-- Four literal original-coordinate equalities, with the exact second-lap
10-column displacement retained. The high carry is the whole seam high exit. -/
theorem first152_head_high (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c k : Nat) (hm : (t,c,k) ∈ headHighRows) :
    coefficientAt Q t c = k + 9 * highAt Q t c := by
  simp only [headHighRows, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact phase22_family Q hQ hE ⟨0, by decide⟩
  · exact phase22_family Q hQ hE ⟨1, by decide⟩
  · simpa only [Nat.zero_add] using (phase30_family Q hQ hE ⟨0, by decide⟩).1
  · simpa only [Nat.zero_add] using (phase30_family Q hQ hE ⟨1, by decide⟩).1

/-- At the two30-type cuts, the whole-source high exit is bounded by the
actual carry of the reversed remainder. Both coordinates use the same edge. -/
theorem first152_high_order (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c : Nat) (hm : (t,c) ∈ highOrderRows) :
    highAt Q t c ≤ highAt Q t (c+1) := by
  simp only [highOrderRows, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (phase30_family Q hQ hE ⟨0, by decide⟩).2
  · exact (phase30_family Q hQ hE ⟨1, by decide⟩).2

/-- Integer row form: coefficient minus nine times the actual high exit. -/
theorem first152_head_high_int (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c k : Nat) (hm : (t,c,k) ∈ headHighRows) :
    (coefficientAt Q t c : Int) - 9 * (highAt Q t c : Int) = (k : Int) := by
  have hp := first152_head_high Q hQ hE t c k hm
  omega

theorem first152_high_order_int (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c : Nat) (hm : (t,c) ∈ highOrderRows) :
    (highAt Q t c : Int) - (highAt Q t (c+1) : Int) ≤ 0 := by
  have hp := first152_high_order Q hQ hE t c hm
  omega

def exportedHeadHighNames : List (String × String × Nat) :=
  [("p_22_24","b_22_24",6), ("p_98_34","b_98_34",6),
   ("p_30_25","b_30_25",0), ("p_106_35","b_106_35",0)]

def exportedHighOrderNames : List (String × String) :=
  [("b_30_25","b_30_26"), ("b_106_35","b_106_36")]

theorem exported_head_high_names_eq : exportedHeadHighNames = headHighRows.map (fun r =>
    ("p_" ++ toString r.1 ++ "_" ++ toString r.2.1,
     "b_" ++ toString r.1 ++ "_" ++ toString r.2.1, r.2.2)) := by decide +kernel

theorem exported_high_order_names_eq : exportedHighOrderNames = highOrderRows.map (fun r =>
    ("b_" ++ toString r.1 ++ "_" ++ toString r.2,
     "b_" ++ toString r.1 ++ "_" ++ toString (r.2+1))) := by decide +kernel

theorem relation_table_sizes : headHighRows.length = 4 ∧ highOrderRows.length = 2 := by
  decide +kernel

#print axioms first152_head_high
#print axioms first152_high_order
#print axioms first152_head_high_int
#print axioms first152_high_order_int
#print axioms exported_head_high_names_eq
#print axioms exported_high_order_names_eq
#print axioms relation_table_sizes
end N152HeadHighCouplings
