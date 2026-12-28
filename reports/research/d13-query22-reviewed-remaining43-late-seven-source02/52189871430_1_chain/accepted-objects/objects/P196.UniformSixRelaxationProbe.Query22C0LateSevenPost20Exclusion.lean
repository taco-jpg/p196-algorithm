import P196.UniformSixRelaxationProbe.Query22C0SeventeenOneLateTailProfile

/-! Shared post-row20 obstruction for the retained late-seven branch.
The eleventh coefficient at row21 is only bounded by eight. The proof
does not select L(22,10) or L(23,9), and needs no twelfth-depth law,
physical boundary equality, M17 premise, or new observation window.
The imported SOURCE02 supplies the shared LateRowsProfile contract. -/
namespace UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion
open Query22ThirdObservedLapTenthRules
open Query22C0SeventeenOneLateTailProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem small_carry {a b q : Nat}
    (eqn : q=(a+b)/10) (small : a≤8) (bit : b≤1) : q=0 := by
  omega

private theorem large_carry {a b q : Nat}
    (eqn : q=(a+b)/10) (lower : 10≤a) (upper : a≤18)
    (bit : b≤1) : q=1 := by
  omega

/-- A same-array late-seven profile cannot have this nine-corner.
The final eleventh-depth premise is only an upper bound of eight.
Only extra.low10 at row21 is used from the Boundary input. -/
theorem late_seven_nine_corner_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (late : LateRowsProfile A L H) (seven : LateSevenRows A L)
    (a217 : A 21 7=6) (a209 : A 20 9=9) (h208 : H 20 8=1)
    (l209 : L 20 9=1) (a2010 : A 20 10=9)
    (l2010 : L 20 10=1) (a2011 : A 20 11=9)
    (small2111 : A 21 11≤8) : False := by
  rcases seven with ⟨a218,_,l284,a228,a237,_,a247,a256,_,a266⟩

  have h209 : H 20 9=1 := by
    have eqn : H 20 9=(A 20 9+H 20 8)/10 :=
      r.high 20 (by decide) 9 (by decide) (by decide)
    rw [a209,h208] at eqn
    exact eqn
  have h2010 : H 20 10=1 := by
    have eqn : H 20 10=(A 20 10+H 20 9)/10 :=
      r.high 20 (by decide) 10 (by decide) (by decide)
    rw [a2010,h209] at eqn
    exact eqn
  have a219 : A 21 9=0 := by
    have eqn : A 21 9=(A 20 9+L 20 9)%10+(A 20 10+H 20 9)%10 :=
      r.even 20 (by decide) (by decide) 9 (by decide) (by decide)
    rw [a209,l209,a2010,h209] at eqn
    exact eqn
  have a2110 : A 21 10=0 := by
    have eqn : A 21 10=(A 20 10+L 20 10)%10+(A 20 11+H 20 10)%10 :=
      r.even 20 (by decide) (by decide) 10 (by decide) (by decide)
    rw [a2010,l2010,a2011,h2010] at eqn
    exact eqn
  have l2110 : L 21 10=0 := small_carry
    (extra.low10 21 (by decide)) small2111
    (r.bounds 21 (by decide) 11).2.1
  have l219 : L 21 9=0 := by
    have eqn : L 21 9=(A 21 10+L 21 10)/10 :=
      r.low 21 (by decide) 9 (by decide) (by decide)
    rw [a2110,l2110] at eqn
    exact eqn
  have h217 : H 21 7=0 := small_carry
    (r.high 21 (by decide) 7 (by decide) (by decide))
    (by omega) (r.bounds 21 (by decide) 6).2.2
  have h218 : H 21 8=0 := by
    have eqn : H 21 8=(A 21 8+H 21 7)/10 :=
      r.high 21 (by decide) 8 (by decide) (by decide)
    rw [a218,h217] at eqn
    exact eqn
  have h219 : H 21 9=0 := by
    have eqn : H 21 9=(A 21 9+H 21 8)/10 :=
      r.high 21 (by decide) 9 (by decide) (by decide)
    rw [a219,h218] at eqn
    exact eqn
  have a229 : A 22 9=0 := by
    have eqn : A 22 9=(A 21 9+L 21 9)%10+(A 21 9+H 21 8)%10 :=
      r.odd 21 (by decide) (by decide) 9 (by decide) (by decide)
    rw [a219,l219,h218] at eqn
    exact eqn
  have a2210 : A 22 10=0 := by
    have eqn : A 22 10=(A 21 10+L 21 10)%10+(A 21 10+H 21 9)%10 :=
      r.odd 21 (by decide) (by decide) 10 (by decide) (by decide)
    rw [a2110,l2110,h219] at eqn
    exact eqn

  -- The actual bit L(22,10) is sufficient; its value is not selected.
  have l229 : L 22 9=0 := small_carry
    (r.low 22 (by decide) 9 (by decide) (by decide))
    (by change A 22 10≤8; omega) (r.bounds 22 (by decide) 10).2.1
  have l228 : L 22 8=0 := by
    have eqn : L 22 8=(A 22 9+L 22 9)/10 :=
      r.low 22 (by decide) 8 (by decide) (by decide)
    rw [a229,l229] at eqn
    exact eqn
  have h228 : H 22 8=1 := large_carry
    (r.high 22 (by decide) 8 (by decide) (by decide))
    (by omega) (by omega) (r.bounds 22 (by decide) 7).2.2
  have h229 : H 22 9=0 := by
    have eqn : H 22 9=(A 22 9+H 22 8)/10 :=
      r.high 22 (by decide) 9 (by decide) (by decide)
    rw [a229,h228] at eqn
    exact eqn
  have a238 : A 23 8=5 := by
    have eqn : A 23 8=(A 22 8+L 22 8)%10+(A 22 9+H 22 8)%10 :=
      r.even 22 (by decide) (by decide) 8 (by decide) (by decide)
    rw [a228,l228,a229,h228] at eqn
    exact eqn
  have a239 : A 23 9=0 := by
    have eqn : A 23 9=(A 22 9+L 22 9)%10+(A 22 10+H 22 9)%10 :=
      r.even 22 (by decide) (by decide) 9 (by decide) (by decide)
    rw [a229,l229,a2210,h229] at eqn
    exact eqn

  -- L(23,9) remains the same free actual bit throughout the next rows.
  have bit239 : L 23 9≤1 := (r.bounds 23 (by decide) 9).2.1
  have l238 : L 23 8=0 := small_carry
    (r.low 23 (by decide) 8 (by decide) (by decide))
    (by change A 23 9≤8; omega) bit239
  have a236 : A 23 6=6 := late.coefficient236
  have h236 : H 23 6=0 := small_carry
    (r.high 23 (by decide) 6 (by decide) (by decide))
    (by omega) (r.bounds 23 (by decide) 5).2.2
  have h237 : H 23 7=0 := by
    have eqn : H 23 7=(A 23 7+H 23 6)/10 :=
      r.high 23 (by decide) 7 (by decide) (by decide)
    rw [a237,h236] at eqn
    exact eqn
  have h238 : H 23 8=0 := by
    have eqn : H 23 8=(A 23 8+H 23 7)/10 :=
      r.high 23 (by decide) 8 (by decide) (by decide)
    rw [a238,h237] at eqn
    exact eqn
  have a248 : A 24 8=10 := by
    have eqn : A 24 8=(A 23 8+L 23 8)%10+(A 23 8+H 23 7)%10 :=
      r.odd 23 (by decide) (by decide) 8 (by decide) (by decide)
    rw [a238,l238,h237] at eqn
    exact eqn
  have a249 : A 24 9=L 23 9 := by
    have eqn : A 24 9=(A 23 9+L 23 9)%10+(A 23 9+H 23 8)%10 :=
      r.odd 23 (by decide) (by decide) 9 (by decide) (by decide)
    have rem : L 23 9%10=L 23 9 := Nat.mod_eq_of_lt (by omega)
    simpa only [a239,h238,Nat.zero_add,Nat.zero_mod,Nat.add_zero,rem] using eqn
  have small249 : A 24 9≤1 := by omega
  have l248 : L 24 8=0 := small_carry
    (r.low 24 (by decide) 8 (by decide) (by decide))
    (by change A 24 9≤8; omega) (r.bounds 24 (by decide) 9).2.1
  have l247 : L 24 7=1 := by
    have eqn : L 24 7=(A 24 8+L 24 8)/10 :=
      r.low 24 (by decide) 7 (by decide) (by decide)
    rw [a248,l248] at eqn
    exact eqn
  have h247 : H 24 7=1 := large_carry
    (r.high 24 (by decide) 7 (by decide) (by decide))
    (by omega) (by omega) (r.bounds 24 (by decide) 6).2.2
  have h248 : H 24 8=1 := by
    have eqn : H 24 8=(A 24 8+H 24 7)/10 :=
      r.high 24 (by decide) 8 (by decide) (by decide)
    rw [a248,h247] at eqn
    exact eqn
  have a257 : A 25 7=10 := by
    have eqn : A 25 7=(A 24 7+L 24 7)%10+(A 24 8+H 24 7)%10 :=
      r.even 24 (by decide) (by decide) 7 (by decide) (by decide)
    rw [a247,l247,a248,h247] at eqn
    exact eqn
  have a258 : A 25 8=L 23 9+1 := by
    have eqn : A 25 8=(A 24 8+L 24 8)%10+(A 24 9+H 24 8)%10 :=
      r.even 24 (by decide) (by decide) 8 (by decide) (by decide)
    have tenZero : (10+0 : Nat)%10=0 := by decide
    have rem : (L 23 9+1)%10=L 23 9+1 := Nat.mod_eq_of_lt (by omega)
    simpa only [a248,l248,a249,h248,tenZero,Nat.zero_add,rem] using eqn
  have small258 : A 25 8≤2 := by omega
  have l257 : L 25 7=0 := small_carry
    (r.low 25 (by decide) 7 (by decide) (by decide))
    (by change A 25 8≤8; omega) (r.bounds 25 (by decide) 8).2.1
  have h256 : H 25 6=1 := large_carry
    (r.high 25 (by decide) 6 (by decide) (by decide))
    (by omega) (by omega) (r.bounds 25 (by decide) 5).2.2
  have h257 : H 25 7=1 := by
    have eqn : H 25 7=(A 25 7+H 25 6)/10 :=
      r.high 25 (by decide) 7 (by decide) (by decide)
    rw [a257,h256] at eqn
    exact eqn
  have a267 : A 26 7=1 := by
    have eqn : A 26 7=(A 25 7+L 25 7)%10+(A 25 7+H 25 6)%10 :=
      r.odd 25 (by decide) (by decide) 7 (by decide) (by decide)
    rw [a257,l257,h256] at eqn
    exact eqn
  have small268 : A 26 8≤6 := by
    have eqn : A 26 8=(A 25 8+L 25 8)%10+(A 25 8+H 25 7)%10 :=
      r.odd 25 (by decide) (by decide) 8 (by decide) (by decide)
    have bit : L 25 8≤1 := (r.bounds 25 (by decide) 8).2.1
    have rem0 : (A 25 8+L 25 8)%10=A 25 8+L 25 8 :=
      Nat.mod_eq_of_lt (by omega)
    have rem1 : (A 25 8+1)%10=A 25 8+1 := Nat.mod_eq_of_lt (by omega)
    rw [h257,rem0,rem1] at eqn
    omega
  have l266 : L 26 6=0 := small_carry
    (r.low 26 (by decide) 6 (by decide) (by decide))
    (by change A 26 7≤8; omega) (r.bounds 26 (by decide) 7).2.1
  have h266 : H 26 6=0 := small_carry
    (r.high 26 (by decide) 6 (by decide) (by decide))
    (by omega) (r.bounds 26 (by decide) 5).2.2
  have h267 : H 26 7=0 := by
    have eqn : H 26 7=(A 26 7+H 26 6)/10 :=
      r.high 26 (by decide) 7 (by decide) (by decide)
    rw [a267,h266] at eqn
    exact eqn
  have a276 : A 27 6=6 := by
    have eqn : A 27 6=(A 26 6+L 26 6)%10+(A 26 7+H 26 6)%10 :=
      r.even 26 (by decide) (by decide) 6 (by decide) (by decide)
    rw [a266,l266,a267,h266] at eqn
    exact eqn
  have small277 : A 27 7≤8 := by
    have eqn : A 27 7=(A 26 7+L 26 7)%10+(A 26 8+H 26 7)%10 :=
      r.even 26 (by decide) (by decide) 7 (by decide) (by decide)
    have bit : L 26 7≤1 := (r.bounds 26 (by decide) 7).2.1
    have rem0 : (1+L 26 7)%10=1+L 26 7 := Nat.mod_eq_of_lt (by omega)
    have rem1 : A 26 8%10=A 26 8 := Nat.mod_eq_of_lt (by omega)
    rw [a267,h267,Nat.add_zero,rem0,rem1] at eqn
    omega
  have l276 : L 27 6=0 := small_carry
    (r.low 27 (by decide) 6 (by decide) (by decide))
    small277 (r.bounds 27 (by decide) 7).2.1

  have a275 : A 27 5=11 := by
    have eqn := late.third.left_fifth.2.2.2.1
    rw [l284] at eqn
    exact eqn
  have a285 : A 28 5=2 := by
    have eqn := late.third.left_fifth.2.2.2.2.2
    rw [l284] at eqn
    exact eqn
  have h275 : H 27 5=1 := large_carry
    (r.high 27 (by decide) 5 (by decide) (by decide))
    (by omega) (by omega) (r.bounds 27 (by decide) 4).2.2
  have a286 : A 28 6=13 := by
    have eqn : A 28 6=(A 27 6+L 27 6)%10+(A 27 6+H 27 5)%10 :=
      r.odd 27 (by decide) (by decide) 6 (by decide) (by decide)
    rw [a276,l276,h275] at eqn
    exact eqn
  have l285 : L 28 5=1 := large_carry
    (r.low 28 (by decide) 5 (by decide) (by decide))
    (by change 10≤A 28 6; omega) (by change A 28 6≤18; omega) (r.bounds 28 (by decide) 6).2.1
  have h285 : H 28 5=0 := small_carry
    (r.high 28 (by decide) 5 (by decide) (by decide))
    (by omega) (r.bounds 28 (by decide) 4).2.2
  have a295 : A 29 5=6 := by
    have eqn : A 29 5=(A 28 5+L 28 5)%10+(A 28 6+H 28 5)%10 :=
      r.even 28 (by decide) (by decide) 5 (by decide) (by decide)
    rw [a285,l285,a286,h285] at eqn
    exact eqn
  have retained : A 29 5=7 := late.third.middle_fifth.1
  omega

#print axioms UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion.late_seven_nine_corner_excluded
end UniformSixRelaxationProbe.Query22C0LateSevenPost20Exclusion
