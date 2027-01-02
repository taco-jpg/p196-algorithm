import P196.OriginalMotifScalarPrefixMinimal

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∀ j, j ≤ p → 2 ≤ (f j).left.length :=
  @P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_length_two

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∀ j, j ≤ p → (f j).left.dropLast ≠ [] :=
  @P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_room

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧
      (∀ j, j ≤ p →
        (g j).motif = (f j).motif ∧
        (g j).right = (f j).right ∧
        (g j).center = (f j).center) ∧
      (g 0).left.length ≤ (f 0).left.length ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).outRight = (e j hj).outRight ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).added = (e j hj).added ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        (v j hj).rightAdded = (e j hj).rightAdded) ∧
      ∃ j, ∃ hj : j < p, ∃ A Y : List Nat,
        (v j hj).overflow = 1 ∧
        (((g j).motif = [6] ∧ (g (j+1)).motif = [12] ∧
          (g j).left = (A ++ [15]) ++ [6] ∧
          (g (j+1)).left = Y ++ [12] ∧
          PairPath (initial 1) (A ++ [15]) Y
            (⟨1,1,0,5,true⟩ : State)) ∨
         ((g j).motif = [12] ∧ (g (j+1)).motif = [6] ∧
          (g j).left = (A ++ [3]) ++ [12] ∧
          (g (j+1)).left = Y ++ [6] ∧
          PairPath (initial 1) (A ++ [3]) Y
            (⟨1,0,1,4,true⟩ : State))) :=
  @P196.OriginalMotifScalarPrefixMinimal.returned_scalar_single_stock_growth_reduction

#print axioms P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_length_two
#print axioms P196.OriginalMotifScalarPrefixMinimal.returned_scalar_left_room
#print axioms P196.OriginalMotifScalarPrefixMinimal.returned_scalar_single_stock_growth_reduction
