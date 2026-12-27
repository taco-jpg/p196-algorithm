import P196.UniformSixRelaxationProbe.Query22C0ThirteenZeroLateBridge

/-! The early depth-eleven ports of the M13 zero-carry arm.
The existing complete late profile supplies the actual row-nineteen
alternative. All recurrences below use the same arrays. Neither an
extra physical premise nor a selected row-twelve mode is introduced. -/
namespace UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly
open Query22ThirdObservedLapTenthRules Query22C0ThirteenZeroLateBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure NineEarlyRows (A L : Nat → Nat → Nat) : Prop where
  coefficient1511 : A 15 11=5
  inlet1511 : L 15 11=1
  coefficient1611 : A 16 11=12
  inlet1610 : L 16 10=1
  coefficient1710 : A 17 10=7
  inlet1710 : L 17 10=1
  coefficient1810 : A 18 10=16
  inlet189 : L 18 9=1

structure TenEarlyRows (A L : Nat → Nat → Nat) : Prop where
  coefficient1511 : A 15 11=6
  inlet1511 : L 15 11=0
  coefficient1611 : A 16 11=13
  inlet1610 : L 16 10=1
  coefficient1710 : A 17 10=8
  inlet1710 : L 17 10=0
  coefficient1810 : A 18 10=17
  inlet189 : L 18 9=1

private theorem early_fibres (x j w u y h z v e f q : Nat)
    (mode : x=5 ∨ x=6)
    (bitj : j≤1) (bite : e≤1) (bith : h≤1) (bitf : f≤1)
    (step15 : w=(x+j)%10+(x+1)%10)
    (low16 : u=(w+e)/10)
    (step16 : y=(4+u)%10+w%10)
    (low17 : 0=(y+h)/10)
    (step17 : z=(y+h)%10+(y+1)%10)
    (low18 : v=(z+f)/10)
    (step18 : q=(2+v)%10+z%10)
    (target : q=9 ∨ q=10) :
    (q=9 ∧ x=5 ∧ j=1 ∧ w=12 ∧ u=1 ∧ y=7 ∧ h=1 ∧ z=16 ∧ v=1) ∨
    (q=10 ∧ x=6 ∧ j=0 ∧ w=13 ∧ u=1 ∧ y=8 ∧ h=0 ∧ z=17 ∧ v=1) := by
  have xrange : 5≤x ∧ x≤6 := by
    rcases mode with five | six <;> constructor <;> omega
  have rem15low : (x+j)%10=x+j := Nat.mod_eq_of_lt (by omega)
  have rem15high : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  have wform : w=2*x+j+1 := by
    rw [rem15low,rem15high] at step15
    omega
  have wrange : 11≤w ∧ w≤14 := by constructor <;> omega
  have uone : u=1 := by omega
  have remw : w%10+10=w := by omega
  have first16 : (4+u)%10=5 := by simpa only [uone]
  have yform : y+5=w := by
    rw [first16] at step16
    omega
  have yrange : 6≤y ∧ y≤9 := by constructor <;> omega
  have small17 : y+h≤9 := by omega
  have not_nine : y≠9 := by
    intro nine
    have hzero : h=0 := by omega
    have znine : z=9 := by simpa only [nine,hzero] using step17
    have vequal : v=f := by
      rw [znine] at low18
      omega
    have first18 : (2+v)%10=2+v := Nat.mod_eq_of_lt (by omega)
    have qform : q=11+f := by
      rw [first18,znine] at step18
      omega
    rcases target with qnine | qten <;> omega
  have yupper : y≤8 := by omega
  have rem17low : (y+h)%10=y+h := Nat.mod_eq_of_lt (by omega)
  have rem17high : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  have zform : z=2*y+h+1 := by
    rw [rem17low,rem17high] at step17
    omega
  have zrange : 13≤z ∧ z≤18 := by constructor <;> omega
  have vone : v=1 := by omega
  have remz : z%10+10=z := by omega
  have first18 : (2+v)%10=3 := by simpa only [vone]
  have qform : q+7=z := by
    rw [first18] at step18
    omega
  rcases mode with five | six
  · have qnine : q=9 := by
      rcases target with nine | ten <;> omega
    exact Or.inl ⟨qnine,five,by omega,by omega,uone,
      by omega,by omega,by omega,vone⟩
  · have qten : q=10 := by
      rcases target with nine | ten <;> omega
    exact Or.inr ⟨qten,six,by omega,by omega,uone,
      by omega,by omega,by omega,vone⟩

/-- The complete same-array predecessor profile selects exactly the
correlated nine or ten early ports. Unmentioned next inlet bits stay free. -/
theorem thirteen_zero_early_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (p : ThirteenZeroLateProfile A L H) :
    (A 19 9=9 ∧ NineEarlyRows A L) ∨
    (A 19 9=10 ∧ TenEarlyRows A L) := by
  have mode : A 15 11=5 ∨ A 15 11=6 :=
    p.original.zero_initial p.zero_mode
  have target : A 19 9=9 ∨ A 19 9=10 := by
    rcases p.middle with nine | ten
    · exact Or.inl nine.1
    · exact Or.inr ten.1
  have bit1511 := (r.bounds 15 (by decide) 11).2.1
  have bit1611 := (r.bounds 16 (by decide) 11).2.1
  have bit1710 := (r.bounds 17 (by decide) 10).2.1
  have bit1810 := (r.bounds 18 (by decide) 10).2.1
  have odd1511 : A 16 11=(A 15 11+L 15 11)%10+(A 15 11+H 15 10)%10 :=
    extra.odd11 15 (by decide) (by decide)
  have low1610 : L 16 10=(A 16 11+L 16 11)/10 :=
    extra.low10 16 (by decide)
  have even1610 : A 17 10=(A 16 10+L 16 10)%10+(A 16 11+H 16 10)%10 :=
    r.even 16 (by decide) (by decide) 10 (by decide) (by decide)
  have low179 : L 17 9=(A 17 10+L 17 10)/10 :=
    r.low 17 (by decide) 9 (by decide) (by decide)
  have odd1710 : A 18 10=(A 17 10+L 17 10)%10+(A 17 10+H 17 9)%10 :=
    r.odd 17 (by decide) (by decide) 10 (by decide) (by decide)
  have low189 : L 18 9=(A 18 10+L 18 10)/10 :=
    r.low 18 (by decide) 9 (by decide) (by decide)
  have even189 : A 19 9=(A 18 9+L 18 9)%10+(A 18 10+H 18 9)%10 :=
    r.even 18 (by decide) (by decide) 9 (by decide) (by decide)
  have selected := early_fibres
    (A 15 11) (L 15 11) (A 16 11) (L 16 10) (A 17 10) (L 17 10)
    (A 18 10) (L 18 9) (L 16 11) (L 18 10) (A 19 9)
    mode bit1511 bit1611 bit1710 bit1810
    (by simpa only [p.original.high1510] using odd1511)
    low1610
    (by simpa only [p.original.coefficient1610,p.original.high1610,Nat.add_zero]
      using even1610)
    (by simpa only [p.zero_mode] using low179)
    (by simpa only [p.original.high179] using odd1710)
    low189
    (by simpa only [p.coefficient189,p.original.high189,Nat.add_zero]
      using even189)
    target
  rcases selected with nine | ten
  · rcases nine with ⟨q,x,j,w,u,y,h,z,v⟩
    exact Or.inl ⟨q,⟨x,j,w,u,y,h,z,v⟩⟩
  · rcases ten with ⟨q,x,j,w,u,y,h,z,v⟩
    exact Or.inr ⟨q,⟨x,j,w,u,y,h,z,v⟩⟩

#print axioms UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly.thirteen_zero_early_core
end UniformSixRelaxationProbe.Query22C0ThirteenZeroEarly
