import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenFirstNinthCarry

/-! The zero second ninth carry leaves only terminal17 or18.
All formulas retain the same free row25 inlet and complete original return. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenNinthReturn
open Query22C0GenericFourteenRowTwentyFour Query22C0GenericFourteenFirstNinthCarry
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem zero_second_modes (x e y j u n l q : Nat)
    (lower : 3≤x) (be : e≤1) (bj : j≤1) (bu : u≤1) (bl : l≤1)
    (small : x+e≤9) (odd : y=2*x+e)
    (low : u=(y+j)/10) (step : n=7+u+y%10)
    (smallNext : n+l≤9) (doubled : q=2*n+l)
    (allowed : q=12 ∨ q=13 ∨ q=14 ∨ q=17 ∨ q=18) :
    x=5 ∧ y=10+e ∧ u=1 ∧ n=8+e ∧ l+e=1 ∧ q=17+e := by
  have range : 6≤y ∧ y≤18 := by constructor <;> omega
  have uone : u=1 := by
    by_cases zero : u=0
    · have ysmall : y≤9 := by rw [zero] at low; omega
      have rem : y%10=y := Nat.mod_eq_of_lt (by omega)
      rw [zero,rem] at step
      omega
    · omega
  have lowerY : 9≤y := by rw [uone] at low; omega
  have notNine : y≠9 := by
    intro nine
    rw [uone,nine] at step
    omega
  have remY : y%10+10=y := by omega
  have yupper : y≤11 := by omega
  have xfive : x=5 := by omega
  have yform : y=10+e := by omega
  have nform : n=8+e := by omega
  have correlation : l+e=1 := by
    rcases allowed with h | h | h | h | h <;> omega
  have qform : q=17+e := by omega
  exact ⟨xfive,yform,uone,nform,correlation,qform⟩

structure ZeroSecondCarryProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenNinthReturnProfile A L H
  row24 : RowTwentyFourProfile A L H
  inlet267 : L 26 7=1
  inlet268 : L 26 8=0
  coefficient249 : A 24 9=9
  inlet249 : L 24 9=1
  high249 : H 24 9=0
  coefficient2410 : A 24 10=13
  high2410 : H 24 10=1
  coefficient259 : A 25 9=3
  inlet259 : L 25 9=0
  high259 : H 25 9=0
  coefficient2510 : A 25 10=5
  coefficient2610 : A 26 10=10+L 25 10
  inlet269 : L 26 9=1
  coefficient279 : A 27 9=8+L 25 10
  inlet279 : L 27 9+L 25 10=1
  terminal : A 29 8=17+L 25 10
  cases : (L 25 10=0 ∧ A 29 8=17) ∨ (L 25 10=1 ∧ A 29 8=18)

theorem fourteen_zero_second_carry_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenNinthReturnProfile A L H)
    (bzero : L 26 8=0) : ZeroSecondCarryProfile A L H := by
  have aone := fourteen_first_ninth_carry_one r p
  have row24 := fourteen_row_twenty_four_core r p.original.original
  have fixed24 : A 24 9=9 ∧ L 24 9=1 ∧ L 24 8=1 := by
    rcases row24.modes with small | large
    · have other := small.1; omega
    · exact large.2
  have a249 := fixed24.1
  have l249 := fixed24.2.1
  have a259 : A 25 9=3 := by
    have relation := p.step259
    omega
  have l259 : L 25 9=0 := by simpa only [bzero] using p.inlet259
  have high249 : H 24 9=(A 24 9+H 24 8)/10 :=
    r.high 24 (by decide) 9 (by decide) (by decide)
  have h249 : H 24 9=0 := by simpa only [a249,row24.high248] using high249
  have low249 : L 24 9=(A 24 10+L 24 10)/10 :=
    r.low 24 (by decide) 9 (by decide) (by decide)
  have bound2410 := (r.bounds 24 (by decide) 10).1
  have bit2410 := (r.bounds 24 (by decide) 10).2.1
  have lower2410 : 9≤A 24 10 := by rw [l249] at low249; omega
  have even249 : A 25 9=(A 24 9+L 24 9)%10+(A 24 10+H 24 9)%10 :=
    r.even 24 (by decide) (by decide) 9 (by decide) (by decide)
  have rem2410 : A 24 10%10=3 := by
    rw [a259,a249,l249,h249,Nat.add_zero] at even249
    omega
  have a2410 : A 24 10=13 := by omega
  have high2410 : H 24 10=(A 24 10+H 24 9)/10 :=
    r.high 24 (by decide) 10 (by decide) (by decide)
  have h2410 : H 24 10=1 := by simpa only [a2410,h249] using high2410
  have high259 : H 25 9=(A 25 9+H 25 8)/10 :=
    r.high 25 (by decide) 9 (by decide) (by decide)
  have h259 : H 25 9=0 := by simpa only [a259,p.high258] using high259
  have even2410 : A 25 10=(A 24 10+L 24 10)%10+(A 24 11+H 24 10)%10 :=
    r.even 24 (by decide) (by decide) 10 (by decide) (by decide)
  have lower2510 : 3≤A 25 10 := by
    have rem : (13+L 24 10)%10=3+L 24 10 := by omega
    rw [a2410,rem] at even2410
    omega
  have low259 : L 25 9=(A 25 10+L 25 10)/10 :=
    r.low 25 (by decide) 9 (by decide) (by decide)
  have small2510 : A 25 10+L 25 10≤9 := by rw [l259] at low259; omega
  have odd2510 : A 26 10=(A 25 10+L 25 10)%10+(A 25 10+H 25 9)%10 :=
    r.odd 25 (by decide) (by decide) 10 (by decide) (by decide)
  have remLow : (A 25 10+L 25 10)%10=A 25 10+L 25 10 := Nat.mod_eq_of_lt (by omega)
  have remHigh : A 25 10%10=A 25 10 := Nat.mod_eq_of_lt (by omega)
  have doubled25 : A 26 10=2*A 25 10+L 25 10 := by
    rw [h259,Nat.add_zero,remLow,remHigh] at odd2510
    omega
  have low269 : L 26 9=(A 26 10+L 26 10)/10 :=
    r.low 26 (by decide) 9 (by decide) (by decide)
  have even269 : A 27 9=(A 26 9+L 26 9)%10+(A 26 10+H 26 9)%10 :=
    r.even 26 (by decide) (by decide) 9 (by decide) (by decide)
  have bit269 := (r.bounds 26 (by decide) 9).2.1
  have a269 : A 26 9=7 := by simpa only [bzero] using p.coefficient269
  have h269 : H 26 9=0 := by simpa only [bzero] using p.high269
  have remSeven : (7+L 26 9)%10=7+L 26 9 := Nat.mod_eq_of_lt (by omega)
  have step269 : A 27 9=7+L 26 9+A 26 10%10 := by
    simpa only [a269,h269,Nat.add_zero,remSeven] using even269
  have allowed : A 29 8=12 ∨ A 29 8=13 ∨ A 29 8=14 ∨ A 29 8=17 ∨ A 29 8=18 := by
    rcases p.cases with h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))
  have doubled : A 29 8=2*A 27 9+L 27 9 := p.same298.trans p.step279
  have be := (r.bounds 25 (by decide) 10).2.1
  have selected := zero_second_modes
    (A 25 10) (L 25 10) (A 26 10) (L 26 10)
    (L 26 9) (A 27 9) (L 27 9) (A 29 8)
    lower2510 be (r.bounds 26 (by decide) 10).2.1 bit269
    (r.bounds 27 (by decide) 9).2.1 small2510 doubled25 low269 step269
    p.small279 doubled allowed
  have cases : (L 25 10=0 ∧ A 29 8=17) ∨ (L 25 10=1 ∧ A 29 8=18) := by
    by_cases zero : L 25 10=0
    · exact Or.inl ⟨zero,by have terminal := selected.2.2.2.2.2; omega⟩
    · have one : L 25 10=1 := by omega
      exact Or.inr ⟨one,by have terminal := selected.2.2.2.2.2; omega⟩
  exact ⟨p,row24,aone,bzero,a249,l249,h249,a2410,h2410,a259,l259,h259,
    selected.1,selected.2.1,selected.2.2.1,selected.2.2.2.1,
    selected.2.2.2.2.1,selected.2.2.2.2.2,cases⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry.fourteen_zero_second_carry_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenZeroSecondCarry
