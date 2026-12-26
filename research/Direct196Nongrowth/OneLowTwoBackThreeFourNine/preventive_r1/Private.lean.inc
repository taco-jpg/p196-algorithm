private theorem four_row_fields (x y z q eta theta phi : Nat)
    (hRows : ThreeNextRows x y z q eta theta phi) (hFour : x=4) :
    y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0 := by
  rcases hRows with h | h | h | h | h | h <;> omega

private theorem one_growth_upper
    (value digit alpha beta : Nat) (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10*alpha=digit+(1+9*alpha)+beta) : value≤11 := by omega

private theorem nine_is_strict (q : Nat → Nat) (k selected : Nat)
    (hLe : k≤selected) (hNine : q k=9)
    (hExit : q selected=10 ∨ q selected=11 ∨ q selected=14) : k<selected := by
  by_cases hEqual : k=selected
  · rw [hEqual] at hNine
    rcases hExit with h | h | h <;> omega
  · omega

private theorem rank_after_one (j selected : Nat) (hBefore : j<selected) :
    selected-(j+1)<selected-j := by omega

