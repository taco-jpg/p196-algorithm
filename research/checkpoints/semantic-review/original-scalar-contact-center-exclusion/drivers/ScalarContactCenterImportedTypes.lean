import P196.OriginalMotifScalarContactCenterExclusion

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarRightStockPositive
open P196.OriginalMotifScalarTwoPrefixObstruction
open P196.OriginalMotifScalarMinimumOneContact
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0)
    (j : Nat) (hj : j < p) (q : Nat)
    (hMotif : (f j).motif = [q])
    (u : State) (Y : List Nat)
    (hRight : (f j).right = [q])
    (hOutput : (e j hj).outRight = [18-q] ++ Y)
    (hTail : PairPath u [] Y (e j hj).finish)
    (hExtreme :
      (q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        (f j).center = some 10) ∨
      (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        (f j).center = some 8)),
    False :=
  @P196.OriginalMotifScalarContactCenterExclusion.returned_scalar_no_empty_extreme_contact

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
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect (f j) ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r = 9 ∨ 12 ≤ r) ∧ r ≤ 18) ∨
         ∃ c : Nat, R = [] ∧ (f j).center = some c ∧
          c % 2 = 0 ∧ 12 ≤ c ∧ c ≤ 18)) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect (f j) < 0 ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ (r ≤ 6 ∨ r = 9)) ∨
         ∃ c : Nat, R = [] ∧ (f j).center = some c ∧
          c % 2 = 0 ∧ c ≤ 6))) :=
  @P196.OriginalMotifScalarContactCenterExclusion.returned_scalar_minimum_one_contact_strict_centers

#print axioms P196.OriginalMotifScalarContactCenterExclusion.returned_scalar_no_empty_extreme_contact
#print axioms P196.OriginalMotifScalarContactCenterExclusion.returned_scalar_minimum_one_contact_strict_centers
