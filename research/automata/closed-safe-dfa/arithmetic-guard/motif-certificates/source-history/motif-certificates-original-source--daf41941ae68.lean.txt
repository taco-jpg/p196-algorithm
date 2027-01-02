import P196.OriginalMotifZeroRightCertificate

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifBaseSafety
open P196.OriginalMotifZeroRightCanonical
open P196.OriginalMotifZeroRightCertificate
set_option autoImplicit false

example {a b c : Frame}
    (e : MotifEdge a b) (d : MotifEdge b c)
    (hne : a.motif ≠ []) (hz : centralDefect a = 0) :
    ∃ e0 : MotifEdge (rightNormalFrame a) (rightNormalFrame b),
      e0.port = e.port ∧ e0.finish = e.finish ∧
      e0.overflow = e.overflow ∧ e0.leftAdded = e.leftAdded ∧
      e0.bridge = e.bridge ∧
      rightCapQuotient a + e0.added = e.added + rightCapQuotient b ∧
      (rightNormalFrame a).right.length < a.motif.length ∧
      (rightNormalFrame b).right.length < b.motif.length ∧
      (∀ k : Nat, a.word k =
        (rightNormalFrame a).word (k + rightCapQuotient a)) ∧
      (∀ k : Nat, b.word k =
        (rightNormalFrame b).word (k + rightCapQuotient b)) :=
  canonical_zero_right_edge e d hne hz

#print axioms P196.OriginalMotifZeroRightCertificate.canonical_zero_right_edge

example
    {p : Nat} (C : BaseSafeMotifCertificate p)
    (hne : ∀ i, (C.frame i).motif ≠ [])
    (hz : ∀ i, centralDefect (C.frame i) = 0) :
    ∃ N : BaseSafeMotifCertificate p,
      (∀ i, N.frame i = rightNormalFrame (C.frame i)) ∧
      (∀ i, N.next i = C.next i) ∧
      (∀ i, (N.frame i).right.length < (N.frame i).motif.length) ∧
      (∀ (i : Fin p) (k : Nat), (C.frame i).word k =
        (N.frame i).word (k + rightCapQuotient (C.frame i))) ∧
      (∀ i, (N.edge i).port = (C.edge i).port ∧
        (N.edge i).finish = (C.edge i).finish ∧
        (N.edge i).overflow = (C.edge i).overflow ∧
        (N.edge i).leftAdded = (C.edge i).leftAdded ∧
        (N.edge i).bridge = (C.edge i).bridge ∧
        rightCapQuotient (C.frame i) + (N.edge i).added =
          (C.edge i).added + rightCapQuotient (C.frame (C.next i))) :=
  zero_right_certificate_normalization C hne hz

#print axioms P196.OriginalMotifZeroRightCertificate.zero_right_certificate_normalization

example
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (e0 : ∀ j, j < p → MotifEdge
      (rightNormalFrame (f j)) (rightNormalFrame (f (j + 1))))
    (hreturn : f p = f 0)
    (hbalance : ∀ j (hj : j < p),
      rightCapQuotient (f j) + (e0 j hj).added =
        (e j hj).added + rightCapQuotient (f (j + 1)))
    (g g0 : Nat → Nat)
    (hg : ∀ j (hj : j < p), g j = (e j hj).added)
    (hg0 : ∀ j (hj : j < p), g0 j = (e0 j hj).added) :
    budgetSum g0 p = budgetSum g p :=
  normalized_return_preserves_gain p f e e0 hreturn hbalance g g0 hg hg0

#print axioms P196.OriginalMotifZeroRightCertificate.normalized_return_preserves_gain
