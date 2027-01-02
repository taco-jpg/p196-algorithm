import P196.OriginalMotifNineCanonicalAlias

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCanonicalAlias

set_option autoImplicit false
set_option Elab.async false

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (gOriginal : Nat → Nat)
    (hgOriginal : ∀ j (hj : j < p), gOriginal j = (e j hj).added)
    (hpositive : 0 < budgetSum gOriginal p),
    ∃ j, ∃ hj : j < p,
      (e j hj).overflow = 0 ∧
      (((e j hj).port.low = 0 ∧
          (rightNineCore (f j)).right.head? = some 14) ∨
        ((e j hj).port.low = 1 ∧
          (rightNineCore (f j)).right.head? = some 4)) :=
  @returned_nine_core_alias_of_positive_gain

example : ∀ {n : Nat}
    (C : MotifDynamics n) (i : Fin n) (p : Nat) (hp : 0 < p)
    (hphase : (certificateState C i 2 p).1 = i)
    (hInput : (C.frame i).motif = [9]),
    ∃ j, ∃ hj : j < p,
      (C.edge (certificateState C i 2 j).1).overflow = 0 ∧
      (((C.edge (certificateState C i 2 j).1).port.low = 0 ∧
          (rightNineCore (C.frame
            (certificateState C i 2 j).1)).right.head? = some 14) ∨
        ((C.edge (certificateState C i 2 j).1).port.low = 1 ∧
          (rightNineCore (C.frame
            (certificateState C i 2 j).1)).right.head? = some 4)) :=
  @nine_phase_return_has_core_alias

#print axioms P196.OriginalMotifNineCanonicalAlias.returned_nine_core_alias_of_positive_gain
#print axioms P196.OriginalMotifNineCanonicalAlias.nine_phase_return_has_core_alias
