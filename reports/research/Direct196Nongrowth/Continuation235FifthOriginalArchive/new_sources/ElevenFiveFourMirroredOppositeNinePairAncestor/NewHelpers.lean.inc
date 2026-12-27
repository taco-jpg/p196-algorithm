private theorem nine_shift_selects_ten (e digit : Nat)
    (hGrowth : e+10*0=digit+9+0) (hCover : e=1 ∨ e=10) :
    e=10 ∧ digit=1 := by
  rcases hCover with hOne | hTen <;> omega

private theorem one_output_back_zero (a inner : Nat)
    (hBack : 0=(a+inner)/10) (hOutput : (a+1)%10=1) :
    a=0 := by
  have hSmall : a≤9 := by omega
  have hDivision := Nat.mod_add_div (a+1) 10
  rw [hOutput] at hDivision
  omega

