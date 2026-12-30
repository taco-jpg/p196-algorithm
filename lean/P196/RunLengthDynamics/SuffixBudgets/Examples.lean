import P196.RunLengthDynamics.SuffixBudgets.SignedGains
import P196.RunLengthDynamics.SuffixBudgets.Uniform

/-! All five rows of REPORT_215 §4's sharp arithmetic table, their attainable
gain vectors, and the conditional ordinary saturation refinements. -/

namespace PaperSuffixBudgets

def tableLabels (j : Fin 5) : List Int :=
  if j.val = 0 then [2] else if j.val = 1 then [2, 6] else
    if j.val = 2 then [2, 8] else if j.val = 3 then [2, 6, 10] else [2, 8, 14]

def tableModuli (j : Fin 5) : List Nat :=
  if j.val = 0 then [9] else if j.val = 1 then [9, 9] else
    if j.val = 2 then [9, 3] else if j.val = 3 then [9, 9, 9] else [9, 3, 3]

def tableGains (j : Fin 5) : List Nat :=
  if j.val = 0 then [9] else if j.val = 1 then [9, 9] else
    if j.val = 2 then [6, 3] else if j.val = 3 then [9, 9, 9] else [3, 3, 3]

def tableBound (j : Fin 5) : Nat :=
  if j.val = 1 then 72 else if j.val = 3 then 108 else 36

def tableRefined (j : Fin 5) : Nat :=
  if j.val = 1 then 72 else if j.val = 3 then 114 else 42

theorem exact_table_data : ∀ j : Fin 5,
    bandModuli (tableLabels j) = tableModuli j ∧
      optimalGains (bandModuli (tableLabels j)) = tableGains j ∧
      4 * optimalTotal (bandModuli (tableLabels j)) = tableBound j := by
  decide +kernel

theorem table_attains_minimum (j : Fin 5) :
    ChargeFeasible (bandCharges (tableLabels j)) (tableGains j) ∧
      4 * (tableGains j).sum = tableBound j ∧
      ∀ gs, ChargeFeasible (bandCharges (tableLabels j)) gs →
        (tableGains j).sum ≤ gs.sum := by
  have ht := exact_table_data j
  have hm := band_exact_minimum (tableLabels j)
  rw [ht.2.1] at hm
  exact ⟨hm.1, by rw [hm.2.1, ht.2.2], fun gs h => by rw [hm.2.1]; exact hm.2.2 gs h⟩

open DecimalDigits FoldedDecimal OverflowCarryNormalization

theorem table_actual_period_bounds (j : Fin 5) (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hreturn : (iterPairs q L m).2 0 = q 0)
    (gs : List Nat) (hwidth : (iterPairs q L m).1 = L + 2 * gs.sum)
    (hcharges : ChargeFeasible (bandCharges (tableLabels j)) gs) :
    tableBound j ≤ m := by
  have hb := actual_band_period_bound q L m ha hreturn (tableLabels j) gs hwidth hcharges
  rwa [(exact_table_data j).2.2] at hb

private theorem refinement_data : ∀ j : Fin 5,
    (j.val = 1 → tableRefined j = tableBound j) ∧
      (j.val ≠ 1 → optimalTotal (bandModuli (tableLabels j)) % 3 = 0 ∧
        optimalTotal (bandModuli (tableLabels j)) % 2 = 1 ∧
        tableRefined j = 4 * optimalTotal (bandModuli (tableLabels j)) + 6) := by
  decide +kernel

theorem table_actual_refined_bounds (j : Fin 5) (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : P196.Agent4.WholeWord.prefix3 (iterPairs q L m).2 =
      P196.Agent4.WholeWord.prefix3 q)
    (gs : List Nat) (hwidth : (iterPairs q L m).1 = L + 2 * gs.sum)
    (hcharges : ChargeFeasible (bandCharges (tableLabels j)) gs) (hsix : m % 6 = 0) :
    tableRefined j ≤ m := by
  by_cases hj : j.val = 1
  · rw [(refinement_data j).1 hj]
    exact table_actual_period_bounds j q L m ha (congrArg (fun p => p.a) hreturn) gs hwidth hcharges
  · have hd := (refinement_data j).2 hj
    rw [hd.2.2]
    exact actual_prefix_period_bound q L m ha hL hreturn (tableLabels j) gs hwidth
      hcharges hd.1 hd.2.1 hsix

/-- Simultaneous suffix optimality does not make a vector the unique minimizer
of the total alone. This guards against an unwarranted stronger reading. -/
theorem total_minimizer_not_unique :
    Feasible [9, 3] [6, 3] ∧ Feasible [9, 3] [3, 6] ∧
      ([6, 3] : List Nat).sum = optimalTotal [9, 3] ∧
      ([3, 6] : List Nat).sum = optimalTotal [9, 3] ∧
      ([6, 3] : List Nat) ≠ [3, 6] := by
  simp only [Feasible]
  decide +kernel

end PaperSuffixBudgets

#print axioms PaperSuffixBudgets.exact_table_data
#print axioms PaperSuffixBudgets.table_attains_minimum
#print axioms PaperSuffixBudgets.table_actual_period_bounds
#print axioms PaperSuffixBudgets.table_actual_refined_bounds
#print axioms PaperSuffixBudgets.total_minimizer_not_unique
