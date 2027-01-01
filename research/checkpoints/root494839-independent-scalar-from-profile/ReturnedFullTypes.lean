import P196.OriginalMotifScalarReturnedNormalForm
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifScalarReturnedNormalForm
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
set_option autoImplicit false
#check (actual_profile_returned_scalar_normal_form :
  ∀ (q : Nat → Nat) (L threshold : Nat), Admissible L q →
    ∀ (c : Candidate), ActualProfile q L threshold c →
    ∀ (u p : Nat), 0 < p →
    ∀ (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1))),
    f p = f 0 →
    (∀ j, j < p → noBadDFA.accepts ((f j).word 0)) →
    (f 0).motif ≠ [] → ∀ k : Nat,
    foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (f 0).word k →
    ∃ (g : Nat → Frame) (k' : Nat)
      (d : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧
      (∀ j, j < p → noBadDFA.accepts ((g j).word 0)) ∧
      foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
        (g 0).word k' ∧
      (∀ j, (g j).left = (f j).left ∧
        (g j).right = (f j).right ∧ (g j).center = (f j).center) ∧
      (∀ j (hj : j < p),
        (d j hj).port = (e j hj).port ∧
        (d j hj).finish = (e j hj).finish) ∧
      (∀ j, j ≤ p → ∃ a : Nat, (g j).motif = [a]))
#print axioms P196.OriginalMotifScalarReturnedNormalForm.actual_profile_returned_scalar_normal_form
