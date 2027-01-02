import P196.OriginalMotifNineCoreBirth

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineCoreBirth

set_option autoImplicit false

example : ∀ {a b : Frame} (e : MotifEdge a b),
    a.motif = [9] → e.outMotif = [9] → e.bridge = [] →
    a.right.head? ≠ some 9 → 0 < e.rightAdded →
    e.overflow = 0 ∧
      ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
        (e.port.low = 1 ∧ a.right.head? = some 4)) :=
  @nine_core_right_birth

example : ∀ {n : Nat} (C : MotifDynamics n) (i : Fin n) (p : Nat),
    0 < p → (certificateState C i 2 p).1 = i →
    (C.frame i).motif = [9] →
    (∀ j, j < p →
      (C.frame (certificateState C i 2 j).1).right.head? ≠ some 9) →
    ∃ j, ∃ hj : j < p,
      0 < (C.edge (certificateState C i 2 j).1).added ∧
      (C.edge (certificateState C i 2 j).1).overflow = 0 ∧
      (((C.edge (certificateState C i 2 j).1).port.low = 0 ∧
          (C.frame (certificateState C i 2 j).1).right.head? = some 14) ∨
        ((C.edge (certificateState C i 2 j).1).port.low = 1 ∧
          (C.frame (certificateState C i 2 j).1).right.head? = some 4)) :=
  @nine_core_phase_return_has_alias

#print axioms P196.OriginalMotifNineCoreBirth.nine_core_right_birth
#print axioms P196.OriginalMotifNineCoreBirth.nine_core_phase_return_has_alias
