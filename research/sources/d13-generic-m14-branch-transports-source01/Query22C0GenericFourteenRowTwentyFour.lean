import P196.UniformSixRelaxationProbe.Query22C0GenericFourteenNinthTail

/-! Generic M14 transport of the frozen branch source.
The numerical declarations and core proof bodies are preserved exactly.
The complete generic parent remains attached; native verification is pending. -/
namespace UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour
open Query22ThirdObservedLapTenthRules Query22C0GenericFourteenNinthTail
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem row24_modes (a z l e : Nat)
    (ba : a≤1) (bz : z≤18) (bl : l≤1) (be : e≤1)
    (low : l=(z+e)/10) (step : 10+5*a=5+l+z%10) :
    (a=0 ∧ (z=5 ∨ z=14)) ∨ (a=1 ∧ z=9 ∧ e=1 ∧ l=1) := by
  by_cases azero : a=0
  · by_cases lzero : l=0
    · have small : z<10 := by omega
      have rem : z%10=z := Nat.mod_eq_of_lt small
      exact Or.inl ⟨azero,Or.inl (by omega)⟩
    · have lone : l=1 := by omega
      have lower : 9≤z := by omega
      have notNine : z≠9 := by intro nine; rw [nine] at step; omega
      have rem : z%10+10=z := by omega
      exact Or.inl ⟨azero,Or.inr (by omega)⟩
  · have aone : a=1 := by omega
    have remBound : z%10<10 := Nat.mod_lt _ (by decide)
    have lone : l=1 := by omega
    have remNine : z%10=9 := by omega
    have znine : z=9 := by omega
    have eone : e=1 := by omega
    exact Or.inr ⟨aone,znine,eone,lone⟩

structure RowTwentyFourProfile (A L H : Nat → Nat → Nat) : Prop where
  original : FourteenNinthTailProfile A L H
  high248 : H 24 8=0
  modes :
    (L 26 7=0 ∧ (A 24 9=5 ∨ A 24 9=14)) ∨
    (L 26 7=1 ∧ A 24 9=9 ∧ L 24 9=1 ∧ L 24 8=1)

theorem fourteen_row_twenty_four_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : FourteenNinthTailProfile A L H) :
    RowTwentyFourProfile A L H := by
  have ba := (r.bounds 26 (by decide) 7).2.1
  have bz := (r.bounds 24 (by decide) 9).1
  have bl := (r.bounds 24 (by decide) 8).2.1
  have be := (r.bounds 24 (by decide) 9).2.1
  have bh := (r.bounds 24 (by decide) 7).2.2
  have high248 : H 24 8=(A 24 8+H 24 7)/10 :=
    r.high 24 (by decide) 8 (by decide) (by decide)
  have h248 : H 24 8=0 := by rw [p.coefficient248] at high248; omega
  have low248 : L 24 8=(A 24 9+L 24 9)/10 :=
    r.low 24 (by decide) 8 (by decide) (by decide)
  have even248 : A 25 8=(A 24 8+L 24 8)%10+(A 24 9+H 24 8)%10 :=
    r.even 24 (by decide) (by decide) 8 (by decide) (by decide)
  have a258 : A 25 8=10+5*L 26 7 := by
    rcases p.eighth_modes with small | large
    · have a := small.1
      have e := small.2.2.2
      omega
    · have a := large.1
      have e := large.2.2.2
      omega
  have rem : (5+L 24 8)%10=5+L 24 8 := Nat.mod_eq_of_lt (by omega)
  have step : 10+5*L 26 7=5+L 24 8+A 24 9%10 := by
    simpa only [a258,p.coefficient248,h248,Nat.add_zero,rem] using even248
  exact ⟨p,h248,row24_modes (L 26 7) (A 24 9) (L 24 8) (L 24 9)
    ba bz bl be low248 step⟩

#print axioms UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour.fourteen_row_twenty_four_core
end UniformSixRelaxationProbe.Query22C0GenericFourteenRowTwentyFour
