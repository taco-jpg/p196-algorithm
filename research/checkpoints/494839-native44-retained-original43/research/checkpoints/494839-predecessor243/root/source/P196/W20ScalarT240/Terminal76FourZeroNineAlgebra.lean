import P196.W20ScalarT240.Terminal76FifthFourZeroAlgebra

/-! Exact following carries and eighth-column bound after D76 prefix1204409. -/
namespace W20ScalarT240.Terminal76FourZeroNine
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem nine_step76 (a : Nat) (ha : a≤1) :
    step 76 [1,2,0,4,4,0,9] a=[3,2,4,8,4,9+a] := by
  have q : (9+a)/10=a := by omega
  have h := Terminal76FifthFourZero.zero_seventh_step76 9 a (by decide) ha
  simpa only [q] using h

theorem nine_step77 (a b : Nat) (ha : a≤1) (hb : b≤1)
    (cut : 1=(9+a+b)/10) :
    step 77 [3,2,4,8,4,9+a] b=
      [7,4,8,16,9,(9+a)%10+(9+a+b)%10] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> first | rfl | omega

theorem nine_sixth_values (a b : Nat) (ha : a≤1) (hb : b≤1)
    (cut : 1=(9+a+b)/10) :
    (9+a)%10+(9+a+b)%10=0 ∨
    (9+a)%10+(9+a+b)%10=1 ∨
    (9+a)%10+(9+a+b)%10=9 := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with a0 | a1
  · have b1 : b=1 := by omega
    exact Or.inr (Or.inr (by omega))
  · have value : (9+a)%10+(9+a+b)%10=b := by omega
    have bc : b=0 ∨ b=1 := by omega
    rcases bc with b0 | b1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

theorem nine_step78 (x c : Nat) (hx : x=0 ∨ x=1 ∨ x=9) (hc : c≤1) :
    step 78 [7,4,8,16,9,x] c=
      [8,11,12,15,6+(x+c)/10,(x+1)%10+(9+(x+c)/10)%10] := by
  have cc : c=0 ∨ c=1 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases cc with rfl | rfl <;> rfl

def ReturnSixthProfile (a b c e x z w : Nat) : Prop :=
  (a=0 ∧ b=1 ∧ c=0 ∧ e=1 ∧ x=9 ∧ z=9 ∧ w=9) ∨
  (a=1 ∧ x=b ∧ z=10+b ∧ w=2*b+e)

theorem nine_return_profile (a b c e x z w : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (first : 1=(9+a+b)/10)
    (ex : x=(9+a)%10+(9+a+b)%10)
    (upper : 0=(x+c)/10)
    (ez : z=(x+1)%10+(9+(x+c)/10)%10)
    (last : 1=(z+e)/10)
    (ew : w=z%10+(z+e)%10) : ReturnSixthProfile a b c e x z w := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with a0 | a1
  · have b1 : b=1 := by omega
    have x9 : x=9 := by omega
    have c0 : c=0 := by omega
    have z9 : z=9 := by omega
    have e1 : e=1 := by omega
    have w9 : w=9 := by omega
    exact Or.inl ⟨a0,b1,c0,e1,x9,z9,w9⟩
  · have xb : x=b := by omega
    have zz : z=10+b := by omega
    have ww : w=2*b+e := by omega
    exact Or.inr ⟨a1,xb,zz,ww⟩

theorem nine_step79 (z e : Nat) (hz : z=9 ∨ z=10 ∨ z=11) (he : e≤1)
    (cut : 1=(z+e)/10) :
    step 79 [8,11,12,15,6,z] e=
      [17,3,6,11,14,z%10+(z+e)%10] := by
  have ec : e=0 ∨ e=1 := by omega
  rcases hz with rfl | rfl | rfl <;> rcases ec with rfl | rfl <;>
    first | rfl | omega

theorem nine_eighth_arithmetic (v a b d y f : Nat)
    (vb : v≤18) (ab : a≤1) (bb : b≤1)
    (ed : d=(v+a)/10)
    (ey : y=v%10+(9+d)%10)
    (ef : f=(y+d)%10+(y+b)%10)
    (upper : f≤9) : v≤5 ∨ (9≤v ∧ v≤14) := by
  have vc : v≤8 ∨ v=9 ∨ 10≤v := by omega
  rcases vc with low | nine | high
  · have d0 : d=0 := by omega
    have yv : y=v+9 := by omega
    by_cases v0 : v=0
    · exact Or.inl (by omega)
    · have positive : 1≤v := by omega
      have linear : f+2=v+v+b := by omega
      exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,by omega⟩
  · have d1 : d=1 := by omega
    have yv : y+10=v := by omega
    have linear : f+19=v+v+b := by omega
    exact Or.inr ⟨by omega,by omega⟩

theorem nine_eighth_step76 (v a : Nat) (hv : v≤18) (ha : a≤1) :
    step 76 [1,2,0,4,4,0,9,v] a=
      [3,2,4,8,4,9+(v+a)/10,v%10+(9+(v+a)/10)%10] := by
  have vc : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
      v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases vc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rfl

theorem nine_eighth_step77 (d y b : Nat) (hd : d≤1) (hy : y≤18) (hb : b≤1) :
    (step 77 [3,2,4,8,4,9+d,y] b).getD 6 0=
      (y+d)%10+(y+b)%10 := by
  have dc : d=0 ∨ d=1 := by omega
  have yc : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨
      y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases dc with rfl | rfl <;>
    rcases yc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bc with rfl | rfl <;> rfl

#print axioms nine_step76
#print axioms nine_step77
#print axioms nine_sixth_values
#print axioms nine_step78
#print axioms nine_return_profile
#print axioms nine_step79
#print axioms nine_eighth_arithmetic
#print axioms nine_eighth_step76
#print axioms nine_eighth_step77
end W20ScalarT240.Terminal76FourZeroNine
