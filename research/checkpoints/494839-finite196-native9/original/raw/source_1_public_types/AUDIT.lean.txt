import P196.OriginalMotifWidthBudget

/-! Complete quantified imported types for the exact original width budget. -/
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget P196.Agent4.WholeWord

example : ∀ (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : prefix3 (iterPairs q L t).2 = prefix3 q),
    2 * (iterPairs q L t).1 ≤ 2 * L + t ∧
      t + 4 * L ≤ 4 * (iterPairs q L t).1 :=
  @P196.OriginalMotifWidthBudget.actual_closed_prefix_width_tight_bounds

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hphase : (certificateState C i k t).1 = i)
    (hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length),
    (iterPairs q L t).1 = L +
        2 * ((C.frame i).motif.length * (certificateState C i 0 t).2) ∧
      4 * ((C.frame i).motif.length * (certificateState C i 0 t).2) ≤ t ∧
      t ≤ 8 * ((C.frame i).motif.length * (certificateState C i 0 t).2) ∧
      (t = 4 * ((C.frame i).motif.length *
        (certificateState C i 0 t).2) → t % 8 = 0) :=
  @P196.OriginalMotifWidthBudget.supplied_motif_phase_width_budget

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat)
    (hphase : (certificateState C i k t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i k j).1).finish
        (C.frame (certificateState C i k j).1).center).toList.length),
    (C.frame i).motif.length * (certificateState C i 0 t).2 =
      budgetSum x t :=
  @P196.OriginalMotifWidthBudget.phase_cycle_terminal_gain

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length),
    0 < budgetSum x t ∧
      4 * budgetSum x t ≤ t ∧ t ≤ 8 * budgetSum x t ∧
      (t = 4 * budgetSum x t → t % 8 = 0) :=
  @P196.OriginalMotifWidthBudget.motif_phase_terminal_frequency

#print axioms P196.OriginalMotifWidthBudget.actual_closed_prefix_width_tight_bounds
#print axioms P196.OriginalMotifWidthBudget.supplied_motif_phase_width_budget
#print axioms P196.OriginalMotifWidthBudget.phase_cycle_terminal_gain
#print axioms P196.OriginalMotifWidthBudget.motif_phase_terminal_frequency
