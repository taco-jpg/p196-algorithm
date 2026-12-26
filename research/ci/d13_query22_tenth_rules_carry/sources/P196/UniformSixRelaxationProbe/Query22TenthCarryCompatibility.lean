import P196.UniformSixRelaxationProbe.Query22ThirdObservedLapTenthRules

/-! Necessary depth-nine/depth-ten carry compatibility on arbitrary SAME arrays.
The coefficient9 boundary is retained explicitly. These statements assume no
hidden time period and no selected finite-model values. -/
namespace UniformSixRelaxationProbe.Query22TenthCarryCompatibility
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

def CarryBoundary (a low9 low10 high9 high10 : Nat) : Prop :=
  (a≤8 ∧ low9=0 ∧ high10=0) ∨
  (a=9 ∧ low9=low10 ∧ high10=high9) ∨
  (10≤a ∧ low9=1 ∧ high10=1)

private theorem scalar_carry_boundary (a e p b q : Nat)
    (ha : a≤18) (he : e≤1) (hp : p≤1)
    (low : b=(a+e)/10) (high : q=(a+p)/10) :
    CarryBoundary a b e p q := by
  by_cases hsmall : a≤8
  · left
    exact ⟨hsmall,by omega,by omega⟩
  · by_cases hnine : a=9
    · right
      left
      exact ⟨hnine,by omega,by omega⟩
    · right
      right
      exact ⟨by omega,by omega,by omega⟩

private theorem scalar_odd_balance (a e p b q y : Nat)
    (low : b=(a+e)/10) (high : q=(a+p)/10)
    (step : y=(a+e)%10+(a+p)%10) :
    y+10*(b+q)=2*a+e+p := by
  omega

private theorem scalar_even_interval (a e z q b y : Nat)
    (low : b=(a+e)/10)
    (step : y=(a+e)%10+(z+q)%10) :
    a+e≤y+10*b ∧ y+10*b≤a+e+9 := by
  constructor <;> omega

private theorem scalar_positive_low (a e : Nat) (he : e≤1)
    (low : 1=(a+e)/10) : 9≤a := by
  omega

theorem tenth_carry_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤34) :
    CarryBoundary (A i 10) (L i 9) (L i 10) (H i 9) (H i 10) := by
  have ha : A i 10≤18 := (r.bounds i hi 10).1
  have he : L i 10≤1 := (r.bounds i hi 10).2.1
  have hp : H i 9≤1 := (r.bounds i hi 9).2.2
  have low : L i 9=(A i 10+L i 10)/10 :=
    r.low i hi 9 (by decide) (by decide)
  have high : H i 10=(A i 10+H i 9)/10 :=
    r.high i hi 10 (by decide) (by decide)
  exact scalar_carry_boundary _ _ _ _ _ ha he hp low high

theorem tenth_carry_disagreement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤34)
    (hne : H i 10≠L i 9) :
    A i 10=9 ∧ H i 9≠L i 10 := by
  rcases tenth_carry_profile r i hi with hsmall | hnine | hlarge
  · rcases hsmall with ⟨_ha,hb,hq⟩
    exact False.elim (hne (hq.trans hb.symm))
  · rcases hnine with ⟨ha,hb,hq⟩
    refine ⟨ha,?_⟩
    intro he
    exact hne (hq.trans (he.trans hb.symm))
  · rcases hlarge with ⟨_ha,hb,hq⟩
    exact False.elim (hne (hq.trans hb.symm))

theorem tenth_odd_balance {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤33) (hodd : i%2=1) :
    A (i+1) 10+10*(L i 9+H i 10)=2*A i 10+L i 10+H i 9 := by
  have hib : i≤34 := by omega
  have low : L i 9=(A i 10+L i 10)/10 :=
    r.low i hib 9 (by decide) (by decide)
  have high : H i 10=(A i 10+H i 9)/10 :=
    r.high i hib 10 (by decide) (by decide)
  have step : A (i+1) 10=(A i 10+L i 10)%10+(A i 10+H i 9)%10 :=
    r.odd i hi hodd 10 (by decide) (by decide)
  exact scalar_odd_balance _ _ _ _ _ _ low high step

theorem tenth_even_interval {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤34) (heven : i%2=0) :
    A i 10+L i 10≤A (i+1) 10+10*L i 9 ∧
    A (i+1) 10+10*L i 9≤A i 10+L i 10+9 := by
  have low : L i 9=(A i 10+L i 10)/10 :=
    r.low i hi 9 (by decide) (by decide)
  have step : A (i+1) 10=(A i 10+L i 10)%10+(A i 11+H i 10)%10 :=
    r.even i hi heven 10 (by decide) (by decide)
  exact scalar_even_interval _ _ _ _ _ _ low step

theorem low_nine_one_forces_tenth_at_least_nine {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤34) (hone : L i 9=1) :
    9≤A i 10 := by
  have he : L i 10≤1 := (r.bounds i hi 10).2.1
  have low : L i 9=(A i 10+L i 10)/10 :=
    r.low i hi 9 (by decide) (by decide)
  rw [hone] at low
  exact scalar_positive_low _ _ he low

theorem zero_tenth_odd_successor_bound {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤33) (hodd : i%2=1)
    (ha : A i 10=0) : A (i+1) 10≤2 := by
  have hib : i≤34 := by omega
  have he : L i 10≤1 := (r.bounds i hib 10).2.1
  have hp : H i 9≤1 := (r.bounds i hib 9).2.2
  have balance : A (i+1) 10+10*(L i 9+H i 10)=
      2*A i 10+L i 10+H i 9 := tenth_odd_balance r i hi hodd
  omega

theorem zero_tenth_one_low_nine_excluded {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (i : Nat) (hi : i≤34)
    (ha : A i 10=0) (hl : L i 9=1) : False := by
  have hbound : 9≤A i 10 :=
    low_nine_one_forces_tenth_at_least_nine r i hi hl
  omega

#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.tenth_carry_profile
#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.tenth_carry_disagreement
#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.tenth_odd_balance
#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.tenth_even_interval
#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.low_nine_one_forces_tenth_at_least_nine
#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.zero_tenth_odd_successor_bound
#print axioms UniformSixRelaxationProbe.Query22TenthCarryCompatibility.zero_tenth_one_low_nine_excluded
end UniformSixRelaxationProbe.Query22TenthCarryCompatibility
