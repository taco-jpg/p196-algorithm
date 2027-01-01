import P196.OriginalMotifWidthBudget

/-!
A local strict lower-potential step is charged to the exact returned-width
budget. This uses the admitted lower_potential_step and the admitted
iterPairs_lower_potential telescope unchanged. No finite case analysis,
quarter-clock classifier, or new potential induction is introduced.

The private iteration-composition adapter is literal from the existing
PaperLowCenters.iterPairs_add proof (source b89b0e0e). It needs only the
original iterPairs definition and congrArg, not that module's old objects.
All public conclusions concern the SAME supplied original interval.
-/
namespace P196.OriginalMotifPotentialLoss

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalWidthGrowth
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifPositiveReturn P196.OriginalMotifCycleBudget
open P196.OriginalMotifWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem iterPairs_add (q : Nat → Nat) (L s t : Nat) :
    iterPairs (iterPairs q L s).2 (iterPairs q L s).1 t = iterPairs q L (s+t) := by
  induction t with
  | zero => simp [iterPairs]
  | succ t ih =>
      have h := congrArg
        (fun p : Nat × (Nat → Nat) => (nextWidth p.2 p.1, nextColumns p.2 p.1)) ih
      simpa only [iterPairs, Nat.add_assoc] using h

/-- The exact local potential slack is bounded by the global returned-width
slack. Both inequalities use the actual j and j+1 rows of the same interval. -/
theorem actual_step_loss_bound
    (q : Nat → Nat) (L T j : Nat) (ha : Admissible L q)
    (hj : j < T) (hhead : (iterPairs q L T).2 0 = q 0) :
    lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
        4*(iterPairs q L j).1 ≤
      lowerPotential ((iterPairs q L j).2 0) +
        4*(iterPairs q L (j+1)).1 ∧
    lowerPotential ((iterPairs q L j).2 0) +
        4*(iterPairs q L (j+1)).1 + T + 4*L ≤
      lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
        4*(iterPairs q L j).1 + 4*(iterPairs q L T).1 := by
  have hstep := lower_potential_step (iterPairs q L j).2
    (iterPairs q L j).1 (iterPairs_admissible q L j ha)
  change lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
      4*(iterPairs q L j).1 ≤
    lowerPotential ((iterPairs q L j).2 0) +
      4*(iterPairs q L (j+1)).1 at hstep
  have hleft := iterPairs_lower_potential q L j ha
  have hright := iterPairs_lower_potential
    (iterPairs q L (j+1)).2 (iterPairs q L (j+1)).1 (T-(j+1))
    (iterPairs_admissible q L (j+1) ha)
  have hjoin : (j+1)+(T-(j+1)) = T := by omega
  rw [iterPairs_add, hjoin, hhead] at hright
  exact ⟨hstep, by omega⟩

private theorem phase_word_budget {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length) :
    (iterPairs (columns ((C.frame i).word 2))
      (width ((C.frame i).word 2)) t).2 0 =
        columns ((C.frame i).word 2) 0 ∧
    (iterPairs (columns ((C.frame i).word 2))
      (width ((C.frame i).word 2)) t).1 =
        width ((C.frame i).word 2) + 2*budgetSum x t := by
  let q := columns ((C.frame i).word 2)
  let L := width ((C.frame i).word 2)
  have hready := (motif_edge_sound (C.edge i) 2).1
  have ha : Admissible L q := ready_admissible hready
  have hentry : foldPrefix L q = (C.frame i).word 2 := ready_fold hready
  have hreturn : C.frame (certificateState C i 2 t).1 = C.frame i :=
    congrArg C.frame hphase
  have hmotif := positive_frame_return_nonempty C i 2 t ht hreturn
  have hpos : 0 < (C.frame i).motif.length := List.length_pos_iff.mpr hmotif
  have hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (2+1)).length := by
    simp only [motifPower, List.length_append, List.length_nil]
    omega
  have hcoords :=
    certificate_return_initial_columns C i 2 q L t 3 ha hentry hreturn hroom
  have hbudget := supplied_motif_phase_width_budget C i 2 t q L
    ha hentry hphase hroom
  have hterminal := phase_cycle_terminal_gain C i 2 t hphase x hx
  have hwidth := hbudget.1
  rw [hterminal] at hwidth
  exact ⟨hcoords 0 (by decide), hwidth⟩

/-- Upper equality forces every original step in the finite cycle to be tight
for the admitted lower potential. No periodic extension is used. -/
theorem motif_upper_equality_steps_tight {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (hequality : t = 8*budgetSum x t) :
    ∀ j : Nat, j < t →
      lowerPotential
          ((iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) (j+1)).2 0) + 1 +
        4*(iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).1 =
      lowerPotential
          ((iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) j).2 0) +
        4*(iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) (j+1)).1 := by
  let q := columns ((C.frame i).word 2)
  let L := width ((C.frame i).word 2)
  have ha : Admissible L q := ready_admissible (motif_edge_sound (C.edge i) 2).1
  have hw := phase_word_budget C i t ht hphase x hx
  change (iterPairs q L t).2 0 = q 0 ∧
    (iterPairs q L t).1 = L + 2*budgetSum x t at hw
  intro j hj
  have hlocal := actual_step_loss_bound q L t j ha hj hw.1
  change lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
      4*(iterPairs q L j).1 =
    lowerPotential ((iterPairs q L j).2 0) +
      4*(iterPairs q L (j+1)).1
  omega

/-- A single strict original potential step excludes the upper boundary
t=8E and gives the integral strict cap t+1 <= 8E. -/
theorem motif_period_strict_of_step_loss {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (j : Nat) (hj : j < t)
    (hloss :
      lowerPotential
          ((iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) (j+1)).2 0) + 1 +
        4*(iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).1 <
      lowerPotential
          ((iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) j).2 0) +
        4*(iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) (j+1)).1) :
    t + 1 ≤ 8*budgetSum x t := by
  let q := columns ((C.frame i).word 2)
  let L := width ((C.frame i).word 2)
  have ha : Admissible L q := ready_admissible (motif_edge_sound (C.edge i) 2).1
  have hw := phase_word_budget C i t ht hphase x hx
  change (iterPairs q L t).2 0 = q 0 ∧
    (iterPairs q L t).1 = L + 2*budgetSum x t at hw
  change lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
      4*(iterPairs q L j).1 <
    lowerPotential ((iterPairs q L j).2 0) +
      4*(iterPairs q L (j+1)).1 at hloss
  have hlocal := actual_step_loss_bound q L t j ha hj hw.1
  omega

#print axioms P196.OriginalMotifPotentialLoss.actual_step_loss_bound
#print axioms P196.OriginalMotifPotentialLoss.motif_upper_equality_steps_tight
#print axioms P196.OriginalMotifPotentialLoss.motif_period_strict_of_step_loss

end P196.OriginalMotifPotentialLoss
