import P196.OriginalMotifOuterLoss

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalWidthGrowth
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifPositiveReturn P196.OriginalMotifCycleBudget
open P196.OriginalMotifPotentialLoss

set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L ≠ 0),
    lowerPotential (nextColumns q L 0) + 1 + 4*L +
        (if q 0 = 9 then 3 else if 15 ≤ q 0 then 2
          else if 12 ≤ q 0 then 1 else 0) =
      lowerPotential (q 0) + 4*nextWidth q L :=
  @P196.OriginalMotifOuterLoss.original_overflow_potential_loss

example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : 12 ≤ q 0),
    carry q L = 1 ∧
      lowerPotential (nextColumns q L 0) + 1 + 4*L + 1 ≤
        lowerPotential (q 0) + 4*nextWidth q L :=
  @P196.OriginalMotifOuterLoss.original_large_outer_loss

example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : 15 ≤ q 0),
    carry q L = 1 ∧
      lowerPotential (nextColumns q L 0) + 1 + 4*L + 2 =
        lowerPotential (q 0) + 4*nextWidth q L :=
  @P196.OriginalMotifOuterLoss.original_high_outer_loss

example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : q 0 = 9) (hg : carry q L ≠ 0),
    lowerPotential (nextColumns q L 0) + 1 + 4*L + 3 =
      lowerPotential (q 0) + 4*nextWidth q L :=
  @P196.OriginalMotifOuterLoss.original_nine_overflow_loss

example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L ≠ 0)
    (htight : lowerPotential (nextColumns q L 0) + 1 + 4*L =
      lowerPotential (q 0) + 4*nextWidth q L),
    q 0 = 10 ∨ q 0 = 11 :=
  @P196.OriginalMotifOuterLoss.original_tight_overflow_outer

example : ∀ (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hboundary : q 0 = 10 ∨ q 0 = 11 ∨ (q 0 = 9 ∧ carry q L = 0)),
    lowerPotential (nextColumns q L 0) + 1 + 4*L =
      lowerPotential (q 0) + 4*nextWidth q L :=
  @P196.OriginalMotifOuterLoss.original_boundary_steps_tight

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (j : Nat) (hj : j < t)
    (hvisit :
      12 ≤ (iterPairs (columns ((C.frame i).word 2))
        (width ((C.frame i).word 2)) j).2 0 ∨
      ((iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2 0 = 9 ∧
        carry (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2
          (iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) j).1 ≠ 0)),
    t + 1 ≤ 8*budgetSum x t :=
  @P196.OriginalMotifOuterLoss.motif_period_strict_of_outer_loss

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (hequality : t = 8*budgetSum x t),
    ∀ j : Nat, j < t →
      (iterPairs (columns ((C.frame i).word 2))
        (width ((C.frame i).word 2)) j).2 0 ≤ 11 ∧
      ((iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2 0 = 9 →
        carry (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2
          (iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) j).1 = 0) :=
  @P196.OriginalMotifOuterLoss.motif_upper_equality_outer_restriction

#print axioms P196.OriginalMotifOuterLoss.original_overflow_potential_loss
#print axioms P196.OriginalMotifOuterLoss.original_large_outer_loss
#print axioms P196.OriginalMotifOuterLoss.original_high_outer_loss
#print axioms P196.OriginalMotifOuterLoss.original_nine_overflow_loss
#print axioms P196.OriginalMotifOuterLoss.original_tight_overflow_outer
#print axioms P196.OriginalMotifOuterLoss.original_boundary_steps_tight
#print axioms P196.OriginalMotifOuterLoss.motif_period_strict_of_outer_loss
#print axioms P196.OriginalMotifOuterLoss.motif_upper_equality_outer_restriction
