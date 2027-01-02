import P196.OriginalMotifScalarOrdinaryContact
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarMinimumOneContact
open P196.OriginalMotifScalarCanonicalContact
open P196.OriginalMotifScalarPureRightObstruction
open P196.OriginalMotifScalarOrdinaryContact
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0)
    (hAttained : ∃ r : Nat, r ≤ p ∧
      frontStock ((f r).motif.getD 0 0) (f r).right = 1),
    ∃ j : Nat, ∃ hj : j < p, ∃ q : Nat, ∃ u : State,
      ∃ Y R : List Nat,
      (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
      (e j hj).overflow = 1 ∧ (f j).right = q :: R ∧
      (e j hj).outRight = [18-q] ++ Y ∧
      PairPath (e j hj).port [q] [18-q] u ∧
      PairPath u R Y (e j hj).finish ∧
      u.high ≠ (e j hj).port.high ∧
    frontStock q (f j).right = 1 ∧
    R ≠ [] ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect (f j) ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r = 9 ∨ 12 ≤ r) ∧ r ≤ 18) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (f j) < 0 ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9))) :=
  P196.OriginalMotifScalarOrdinaryContact.returned_scalar_minimum_one_ordinary_contact

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∃ (d : Nat) (F : Nat → Frame)
      (E : ∀ j, j < p → MotifEdge (F j) (F (j+1))),
      F p = F 0 ∧
      (∀ j, F j =
        (⟨(f j).left, (f j).motif, (f j).right.drop d, (f j).center⟩ : Frame)) ∧
      (∀ j (hj : j < p),
        (E j hj).overflow = (e j hj).overflow ∧
        (E j hj).port = (e j hj).port ∧
        (E j hj).finish = (e j hj).finish ∧
        (E j hj).outLeft = (e j hj).outLeft ∧
        (E j hj).outMotif = (e j hj).outMotif ∧
        (E j hj).bridge = (e j hj).bridge ∧
        (E j hj).added = (e j hj).added ∧
        (E j hj).leftAdded = (e j hj).leftAdded ∧
        (E j hj).rightAdded = (e j hj).rightAdded ∧
        (e j hj).outRight =
          motifPower (f (j+1)).motif d ++ (E j hj).outRight) ∧
      centralDefect (F 0) ≠ 0 ∧
      (∀ j, j ≤ p →
        frontStock ((f j).motif.getD 0 0) (f j).right =
          d + frontStock ((F j).motif.getD 0 0) (F j).right ∧
        1 ≤ frontStock ((F j).motif.getD 0 0) (F j).right ∧
        (f j).right.length = d + (F j).right.length ∧
        ∀ k : Nat, (f j).word k = (F j).word (k+d)) ∧
    ∃ j : Nat, ∃ hj : j < p, ∃ q : Nat, ∃ u : State,
      ∃ Y R : List Nat,
      (q = 6 ∨ q = 12) ∧ (F j).motif = [q] ∧
      (E j hj).overflow = 1 ∧ (F j).right = q :: R ∧
      (E j hj).outRight = [18-q] ++ Y ∧
      PairPath (E j hj).port [q] [18-q] u ∧
      PairPath u R Y (E j hj).finish ∧
      u.high ≠ (E j hj).port.high ∧
    frontStock q (F j).right = 1 ∧
    R ≠ [] ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect (F j) ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r = 9 ∨ 12 ≤ r) ∧ r ≤ 18) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (F j) < 0 ∧
        ∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9))) :=
  P196.OriginalMotifScalarOrdinaryContact.returned_scalar_canonical_ordinary_contact

#print axioms P196.OriginalMotifScalarOrdinaryContact.returned_scalar_minimum_one_ordinary_contact
#print axioms P196.OriginalMotifScalarOrdinaryContact.returned_scalar_canonical_ordinary_contact
