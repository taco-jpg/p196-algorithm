def OddFiveReturnFrontier (e u : Nat → Nat) (E L start selected : Nat) : Prop :=
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ∃ j b, start≤j ∧ j≤selected ∧ (b=1 ∨ b=8) ∧ Frame e u E L j b ∧
      u j≠9 ∧ (∀ k, start≤k → k<j → u k=9) ∧
      (u j=4 ∨ u j=6 ∨ u j=8) ∧
      (b=8 → u j=8) ∧ (j=selected → u j=8) ∧
      (j<selected → Q j=9) ∧
      BoundaryRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
      ((j<selected ∧ b=8 ∧ u j=8) ∨
       (j<selected ∧ b=1 ∧ u j=4) ∨
       (j=selected ∧ u j=8))
