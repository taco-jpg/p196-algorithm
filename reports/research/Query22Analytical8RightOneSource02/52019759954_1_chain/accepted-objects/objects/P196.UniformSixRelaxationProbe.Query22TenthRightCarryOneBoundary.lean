import P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement

/-! Exact right-carry-one refinement on the same observed Tenth arrays.
This retains both possible right coefficients and both residue-lift alternatives.
Depth11 is only the free coefficient in an existing even depth10 boundary.
No low10, high11, update11, hidden period, or selected witness is assumed. -/
namespace UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem scalar_high_four (p q : Nat) (hp : p≤1)
    (high : q=(4+p)/10) : q=0 := by
  omega

private theorem scalar_boundary_upper (z b e s : Nat) (he : e≤1)
    (boundary : z+b=4+e+(s+b)%10) : z≤14 := by
  have hrem : (s+b)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem scalar_odd_one_discrete (z e w : Nat)
    (he : e≤1) (hz : z≤14) (hw : 9≤w)
    (low : 1=(z+e)/10)
    (step : w=(z+e)%10+z%10) :
    e=1 ∧ w=9 ∧ (z=9 ∨ z=14) := by
  have hfirst : (z+e)%10+10=z+e := by omega
  by_cases hnine : z=9
  · have eone : e=1 := by omega
    rw [hnine,eone] at step
    exact ⟨eone,by omega,Or.inl hnine⟩
  · have hten : 10≤z := by omega
    have hsecond : z%10+10=z := by omega
    have balance : w+20=2*z+e := by omega
    have zfourteen : z=14 := by omega
    have eone : e=1 := by omega
    exact ⟨eone,by omega,Or.inr zfourteen⟩

private theorem scalar_next_low_one (e : Nat) (he : e≤1)
    (low : 1=(9+e)/10) : e=1 := by
  omega

private theorem scalar_nine_boundary (s b e : Nat)
    (hs : s≤18) (hb : b≤1) (_he : e≤1)
    (boundary : 9+b=4+e+(s+b)%10) :
    s+e=5 ∨ s+e=15 := by
  by_cases hsmall : s+b<10
  · have hrem : (s+b)%10=s+b := Nat.mod_eq_of_lt hsmall
    exact Or.inl (by omega)
  · have hrem : (s+b)%10+10=s+b := by omega
    exact Or.inr (by omega)

private theorem scalar_fourteen_boundary (s b e : Nat)
    (hs : s≤18) (he : e≤1)
    (boundary : 14+b=4+e+(s+b)%10) :
    b=0 ∧ e=1 ∧ s=9 := by
  have hrem : (s+b)%10<10 := Nat.mod_lt _ (by decide)
  have bzero : b=0 := by omega
  have eone : e=1 := by omega
  rw [bzero,eone] at boundary
  have residue : s%10=9 := by omega
  exact ⟨bzero,eone,by omega⟩

private theorem tail_right_one {A L : Nat → Nat → Nat}
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L)
    (one : L 9 9=1) : A 9 9=4 ∧ L 10 9=1 := by
  rcases tail.2 with ⟨_a99,l99,_a109,_l108⟩ |
    ⟨a99,_l99,_a109,_l108,l109⟩
  · have impossible : (0 : Nat)=1 := l99.symm.trans one
    cases impossible
  · exact ⟨a99,l109⟩

def RightCarryOneProfile (A L : Nat → Nat → Nat) : Prop :=
  L 9 10=1 ∧ L 10 10=1 ∧ A 10 10=9 ∧
  ((A 9 10=9 ∧ (A 8 11+L 8 10=5 ∨ A 8 11+L 8 10=15)) ∨
    (A 9 10=14 ∧ L 8 9=0 ∧ L 8 10=1 ∧ A 8 11=9))

/-- The positive right tail carry forces an exact discrete depth11 boundary.
The tail and prior even-boundary premises refer to these same three arrays. -/
theorem right_carry_one_discrete_boundary_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L)
    (boundary : Query22TenthEleventhTailRefinement.EleventhBoundary A L)
    (one : L 9 9=1) : RightCarryOneProfile A L := by
  obtain ⟨a99,l109⟩ := tail_right_one tail one
  have high99 : H 9 9=(A 9 9+H 9 8)/10 :=
    r.high 9 (by decide) 9 (by decide) (by decide)
  have h99 : H 9 9=0 :=
    scalar_high_four (H 9 8) (H 9 9)
      (r.bounds 9 (by decide) 8).2.2
      (by simpa only [a99] using high99)
  have bd : A 9 10+L 8 9=4+L 8 10+(A 8 11+L 8 9)%10 := by
    simpa only [one,Nat.mul_one] using boundary.1
  have zupper : A 9 10≤14 :=
    scalar_boundary_upper _ _ _ _
      (r.bounds 8 (by decide) 10).2.1 bd
  have wlower : 9≤A 10 10 :=
    Query22TenthCarryCompatibility.low_nine_one_forces_tenth_at_least_nine
      r 10 (by decide) l109
  have low99 : L 9 9=(A 9 10+L 9 10)/10 :=
    r.low 9 (by decide) 9 (by decide) (by decide)
  have odd910 : A 10 10=(A 9 10+L 9 10)%10+(A 9 10+H 9 9)%10 :=
    r.odd 9 (by decide) (by decide) 10 (by decide) (by decide)
  obtain ⟨eone,wnine,cases_z⟩ :=
    scalar_odd_one_discrete (A 9 10) (L 9 10) (A 10 10)
      (r.bounds 9 (by decide) 10).2.1 zupper wlower
      (by simpa only [one] using low99)
      (by simpa only [h99,Nat.add_zero] using odd910)
  have low109 : L 10 9=(A 10 10+L 10 10)/10 :=
    r.low 10 (by decide) 9 (by decide) (by decide)
  have nextone : L 10 10=1 :=
    scalar_next_low_one (L 10 10)
      (r.bounds 10 (by decide) 10).2.1
      (by simpa only [l109,wnine] using low109)
  refine ⟨eone,nextone,wnine,?_⟩
  rcases cases_z with znine | zfourteen
  · exact Or.inl ⟨znine,
      scalar_nine_boundary (A 8 11) (L 8 9) (L 8 10)
        (r.bounds 8 (by decide) 11).1
        (r.bounds 8 (by decide) 9).2.1
        (r.bounds 8 (by decide) 10).2.1
        (by simpa only [znine] using bd)⟩
  · obtain ⟨bzero,innerone,snine⟩ :=
      scalar_fourteen_boundary (A 8 11) (L 8 9) (L 8 10)
        (r.bounds 8 (by decide) 11).1
        (r.bounds 8 (by decide) 10).2.1
        (by simpa only [zfourteen] using bd)
    exact Or.inr ⟨zfourteen,bzero,innerone,snine⟩

/-- Actual overlapping observations supply the exact tail and boundary
premises. No equality between hidden states of different laps is used. -/
theorem observed_right_carry_one_discrete_boundary
    {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (one : L 9 9=1) : RightCarryOneProfile A L := by
  have tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L :=
    Query22NinthOverlapTailProfile.ninth_overlap_tail_profile A L H
      r.base.current values.1 inlets.1
      r.base.shifted.base values.2 inlets.2
  have boundary : Query22TenthEleventhTailRefinement.EleventhBoundary A L :=
    (Query22TenthEleventhTailRefinement.observed_tenth_eleventh_tail_profile
      r values inlets).2
  exact right_carry_one_discrete_boundary_core r tail boundary one

#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary.right_carry_one_discrete_boundary_core
#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary.observed_right_carry_one_discrete_boundary
end UniformSixRelaxationProbe.Query22TenthRightCarryOneBoundary
