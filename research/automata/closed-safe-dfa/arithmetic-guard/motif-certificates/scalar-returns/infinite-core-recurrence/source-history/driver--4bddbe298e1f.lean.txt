import P196.OriginalMotifInfiniteScalarCoreReturn
open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifInfiniteScalarCoreReturn
set_option autoImplicit false
set_option Elab.async false
example
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    ∃ T : Nat,
      ∃ v : ∀ j : Nat,
        MotifEdge (scalarCore (f (T+j))) (scalarCore (f (T+(j+1)))),
        ∀ j : Nat,
          (v j).overflow = (e (T+j)).overflow ∧
          (v j).port = (e (T+j)).port ∧
          (v j).added =
            (if (e (T+j)).overflow = 0 then 0
              else (f (T+j)).center.toList.length) :=
  infinite_scalar_core_tail f e hinitial

example
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (U : Nat) :
    ∃ (a p : Nat) (g : Nat → Frame)
      (v : ∀ j : Nat, j < p → MotifEdge (g j) (g (j+1))),
      U ≤ a ∧ 0 < p ∧ g p = g 0 ∧
      (∀ j : Nat, g j = scalarCore (f (a+j))) ∧
      ((g 0).motif = [6] ∨ (g 0).motif = [12]) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e (a+j)).overflow ∧
        (v j hj).port = (e (a+j)).port ∧
        (v j hj).added =
          (if (e (a+j)).overflow = 0 then 0
            else (f (a+j)).center.toList.length)) :=
  infinite_scalar_core_return f e hinitial U

#print axioms P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_tail
#print axioms P196.OriginalMotifInfiniteScalarCoreReturn.infinite_scalar_core_return
