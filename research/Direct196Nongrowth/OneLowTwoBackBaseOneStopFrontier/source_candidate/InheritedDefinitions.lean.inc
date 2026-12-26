def BaseOneAdvancedComplete
    (e u : Nat → Nat) (E L currentStop selected : Nat) : Prop :=
  ((let j := currentStop+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (currentStop<selected ∧ selected<L ∧
      (∀ k, currentStop≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L currentStop ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (currentStop+1)=4 → OddFourFourNineProgress e u E L currentStop selected)) ∧
  (u (currentStop+1)=7 → OddSevenFollowing e u E L currentStop selected) ∧
  (currentStop+1<selected → u (currentStop+1)=8 → OddEightFollowing e u E L currentStop selected)

