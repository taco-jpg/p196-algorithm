import P196.OriginalMotifPotentialLoss

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalWidthGrowth
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget

set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L T j : Nat) (ha : Admissible L q)
    (hj : j < T) (hhead : (iterPairs q L T).2 0 = q 0),
    lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
        4*(iterPairs q L j).1 ≤
      lowerPotential ((iterPairs q L j).2 0) +
        4*(iterPairs q L (j+1)).1 ∧
    lowerPotential ((iterPairs q L j).2 0) +
        4*(iterPairs q L (j+1)).1 + T + 4*L ≤
      lowerPotential ((iterPairs q L (j+1)).2 0) + 1 +
        4*(iterPairs q L j).1 + 4*(iterPairs q L T).1 :=
  @P196.OriginalMotifPotentialLoss.actual_step_loss_bound

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (hequality : t = 8*budgetSum x t),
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
          (width ((C.frame i).word 2)) (j+1)).1 :=
  @P196.OriginalMotifPotentialLoss.motif_upper_equality_steps_tight

example : ∀ {p : Nat} (C : MotifDynamics p)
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
          (width ((C.frame i).word 2)) (j+1)).1),
    t + 1 ≤ 8*budgetSum x t :=
  @P196.OriginalMotifPotentialLoss.motif_period_strict_of_step_loss

#print axioms P196.OriginalMotifPotentialLoss.actual_step_loss_bound
#print axioms P196.OriginalMotifPotentialLoss.motif_upper_equality_steps_tight
#print axioms P196.OriginalMotifPotentialLoss.motif_period_strict_of_step_loss
