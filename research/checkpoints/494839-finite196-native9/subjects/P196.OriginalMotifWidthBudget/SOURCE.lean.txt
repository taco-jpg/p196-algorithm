import P196.OriginalMotif196PeriodBound
import P196.OriginalMotifCycleBudget

/-!
Exact width and terminal-growth budgets for original motif phase cycles.
The unchanged first column cancels the accepted lower potential. Together
with the closed-prefix overflow bound this gives 2*widthGain <= period
and period <= 4*widthGain. Exact frame geometry makes widthGain twice
motif length times the accumulated exponent gain.

The terminal endpoint only substitutes the existing cycle-budget identity.
It does not reprove rigid-left transport, carry-port arithmetic, saturation,
phase recurrence, or any concrete certificate witness.
-/
namespace P196.OriginalMotifWidthBudget

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifPositiveReturn P196.OriginalMotifFourObstruction
open P196.OriginalMotif196PeriodBound P196.OriginalMotifCycleBudget
open P196.Agent4.Saturation P196.Agent4.WholeWord

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Cancelling the SAME returned first-column potential sharpens the
existing upper period bound from ten to four times the actual width gain. -/
theorem actual_closed_prefix_width_tight_bounds
    (q : Nat → Nat) (L t : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : prefix3 (iterPairs q L t).2 = prefix3 q) :
    2 * (iterPairs q L t).1 ≤ 2 * L + t ∧
      t + 4 * L ≤ 4 * (iterPairs q L t).1 := by
  have hbudget := actual_closed_prefix_width_bounds q L t ha hL hreturn
  have hhead : (iterPairs q L t).2 0 = q 0 :=
    congrArg Prefix.a hreturn
  have hpotential := iterPairs_lower_potential q L t ha
  rw [hhead] at hpotential
  exact ⟨hbudget.1, by omega⟩

/-- Literal length adapter credited to OriginalMotifCycleBudget. -/
private theorem power_length (B : List Nat) (n : Nat) :
    (motifPower B n).length = B.length * n := by
  induction n with
  | zero => simp [motifPower]
  | succ n ih =>
    simp only [motifPower, List.length_append, ih, Nat.mul_succ]
    omega

/-- Literal fold-width adapter credited to OriginalMotifFourObstruction. -/
private theorem folded_width (q : Nat → Nat) (L : Nat) :
    width (foldPrefix L q) = L := by
  by_cases h : L % 2 = 0
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, if_pos h,
      List.length_append, List.length_reverse, List.length_ofFn,
      Option.toList, List.length_nil]
    omega
  · simp only [width, fullCoefficients, foldPrefix, inputCenter, if_neg h,
      List.length_append, List.length_reverse, List.length_ofFn,
      Option.toList, List.length_cons, List.length_nil]
    omega

private theorem frame_width_gain (f : Frame) (k g : Nat) :
    width (f.word (k + g)) =
      width (f.word k) + 2 * (f.motif.length * g) := by
  simp only [width, fullCoefficients, Frame.word, List.length_append,
    List.length_reverse, power_length]
  rw [show k + g + 1 = (k + 1) + g by omega]
  simp only [Nat.mul_add]
  omega

private theorem supplied_phase_width {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hphase : (certificateState C i k t).1 = i) :
    (iterPairs q L t).1 = L +
      2 * ((C.frame i).motif.length * (certificateState C i 0 t).2) := by
  have hstate : certificateState C i k t =
      (i, k + (certificateState C i 0 t).2) := by
    simpa only [Nat.mul_one] using
      motif_phase_cycle_states C i k t hphase 1
  have hfinish := certificate_iterPairs_frame C i k q L ha hentry t
  rw [hstate] at hfinish
  change foldPrefix (iterPairs q L t).1 (iterPairs q L t).2 =
    (C.frame i).word (k + (certificateState C i 0 t).2) at hfinish
  calc
    (iterPairs q L t).1 =
        width (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2) :=
      (folded_width (iterPairs q L t).2 (iterPairs q L t).1).symm
    _ = width ((C.frame i).word (k + (certificateState C i 0 t).2)) :=
      congrArg width hfinish
    _ = width ((C.frame i).word k) +
        2 * ((C.frame i).motif.length * (certificateState C i 0 t).2) :=
      frame_width_gain (C.frame i) k (certificateState C i 0 t).2
    _ = L + 2 * ((C.frame i).motif.length *
        (certificateState C i 0 t).2) := by
      rw [← hentry, folded_width]

/-- Exact control-phase return, actual entry, true center, and the stable
three-column room are retained. The saturated boundary uses the unchanged
original saturation theorem, without a new enumeration. -/
theorem supplied_motif_phase_width_budget {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (hphase : (certificateState C i k t).1 = i)
    (hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (k + 1)).length) :
    (iterPairs q L t).1 = L +
        2 * ((C.frame i).motif.length * (certificateState C i 0 t).2) ∧
      4 * ((C.frame i).motif.length * (certificateState C i 0 t).2) ≤ t ∧
      t ≤ 8 * ((C.frame i).motif.length * (certificateState C i 0 t).2) ∧
      (t = 4 * ((C.frame i).motif.length *
        (certificateState C i 0 t).2) → t % 8 = 0) := by
  have hreturn : C.frame (certificateState C i k t).1 = C.frame i :=
    congrArg C.frame hphase
  have hcoords :=
    certificate_return_initial_columns C i k q L t 3 ha hentry hreturn hroom
  have hlength := congrArg (fun w : Word => w.pairs.length) hentry
  have hL : 3 ≤ L := by
    simp only [foldPrefix, Frame.word, List.length_ofFn,
      List.length_append] at hlength
    simp only [List.length_append] at hroom
    omega
  have hprefix : prefix3 (iterPairs q L t).2 = prefix3 q := by
    unfold prefix3
    rw [hcoords 0 (by omega), hcoords 1 (by omega), hcoords 2 (by omega)]
  have hwidth := supplied_phase_width C i k t q L ha hentry hphase
  have hbudget := actual_closed_prefix_width_tight_bounds q L t ha hL hprefix
  refine ⟨hwidth, by omega, by omega, ?_⟩
  intro hsaturated
  exact actual_saturated_prefix_return q L t ha hL hprefix (by omega)

/-- The existing terminal budget on the exact control itinerary.
The supplied counter is tied to every original terminalExtra, including
its actual finish port and true center. -/
theorem phase_cycle_terminal_gain {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat)
    (hphase : (certificateState C i k t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i k j).1).finish
        (C.frame (certificateState C i k j).1).center).toList.length) :
    (C.frame i).motif.length * (certificateState C i 0 t).2 =
      budgetSum x t := by
  let f := fun j => C.frame (certificateState C i k j).1
  let e : ∀ j, j < t → MotifEdge (f j) (f (j + 1)) :=
    fun j _ => C.edge (certificateState C i k j).1
  let g := fun j => (C.edge (certificateState C i k j).1).added
  have hreturn : f t = f 0 := congrArg C.frame hphase
  have hbudget := returning_cycle_terminal_budget t f e hreturn g x
    (fun _ _ => rfl) (fun j hj => hx j hj)
  have hsum : ∀ n, k + budgetSum g n = (certificateState C i k n).2 := by
    intro n
    induction n with
    | zero => simp only [budgetSum, certificateState, Nat.add_zero]
    | succ n ih =>
      change k + (budgetSum g n + (C.edge (certificateState C i k n).1).added) =
        (certificateState C i k n).2 +
          (C.edge (certificateState C i k n).1).added
      rw [← ih]
      omega
  have hstate : certificateState C i k t =
      (i, k + (certificateState C i 0 t).2) := by
    simpa only [Nat.mul_one] using
      motif_phase_cycle_states C i k t hphase 1
  have hg : budgetSum g t = (certificateState C i 0 t).2 := by
    have h := hsum t
    rw [hstate] at h
    exact Nat.add_left_cancel h
  change (C.frame i).motif.length * budgetSum g t = budgetSum x t at hbudget
  rw [hg] at hbudget
  exact hbudget

/-- Three copies give the needed room on any positive returned phase.
The exact terminal additions occupy between one eighth and one quarter
of the period; lower-bound saturation requires divisibility by eight.
This is a necessary condition, without a certificate-existence premise. -/
theorem motif_phase_terminal_frequency {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length) :
    0 < budgetSum x t ∧
      4 * budgetSum x t ≤ t ∧ t ≤ 8 * budgetSum x t ∧
      (t = 4 * budgetSum x t → t % 8 = 0) := by
  have hreturn : C.frame (certificateState C i 2 t).1 = C.frame i :=
    congrArg C.frame hphase
  have hmotif := positive_frame_return_nonempty C i 2 t ht hreturn
  have hpositive : 0 < (C.frame i).motif.length :=
    List.length_pos_iff.mpr hmotif
  have hroom : 3 ≤
      ((C.frame i).left ++ motifPower (C.frame i).motif (2 + 1)).length := by
    simp only [motifPower, List.length_append, List.length_nil]
    omega
  have hready := (motif_edge_sound (C.edge i) 2).1
  have hbudget := supplied_motif_phase_width_budget C i 2 t
    (columns ((C.frame i).word 2)) (width ((C.frame i).word 2))
    (ready_admissible hready) (ready_fold hready) hphase hroom
  have hterminal := phase_cycle_terminal_gain C i 2 t hphase x hx
  rw [hterminal] at hbudget
  exact ⟨by omega, hbudget.2.1, hbudget.2.2.1, hbudget.2.2.2⟩

#print axioms P196.OriginalMotifWidthBudget.actual_closed_prefix_width_tight_bounds
#print axioms P196.OriginalMotifWidthBudget.supplied_motif_phase_width_budget
#print axioms P196.OriginalMotifWidthBudget.phase_cycle_terminal_gain
#print axioms P196.OriginalMotifWidthBudget.motif_phase_terminal_frequency

end P196.OriginalMotifWidthBudget
