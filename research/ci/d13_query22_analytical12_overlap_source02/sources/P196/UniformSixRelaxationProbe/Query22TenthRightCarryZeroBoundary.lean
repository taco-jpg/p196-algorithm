import P196.UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement

/-! Necessary right-carry-zero boundary on the SAME observed Tenth arrays.
The Tenth-only core retains both residue lifts. Separate endpoints use an
explicit additional low10 law; no physical supplier or hidden period is assumed. -/
namespace UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem scalar_high_zero (p q : Nat) (hp : p≤1)
    (high : q=p/10) : q=0 := by
  omega

private theorem scalar_odd_zero (z f w : Nat)
    (low : 0=(z+f)/10) (step : w=(z+f)%10+z%10) :
    z+f≤9 ∧ w=2*z+f := by
  have band : z+f≤9 := by omega
  exact ⟨band,by omega⟩

private theorem scalar_le_nine (z f : Nat) (small : z+f≤9) : z≤9 := by
  omega

private theorem scalar_small_high (z q : Nat) (hz : z≤9)
    (high : q=z/10) : q=0 := by
  omega

private theorem scalar_boundary_lifts (s z : Nat) (hs : s≤18)
    (boundary : z+1=1+(s+1)%10) :
    z=(s+1)%10 ∧ (s+1=z ∨ s=z+9) := by
  have residue : z=(s+1)%10 := by omega
  refine ⟨residue,?_⟩
  by_cases small : s+1<10
  · have rem : (s+1)%10=s+1 := Nat.mod_eq_of_lt small
    exact Or.inl (by omega)
  · have rem : (s+1)%10+10=s+1 := by omega
    exact Or.inr (by omega)

private theorem scalar_long_lift (s z f : Nat)
    (hf : f≤1) (hz : z≤9)
    (low : 1=(s+f)/10) (lifts : s+1=z ∨ s=z+9) : s=z+9 := by
  rcases lifts with short | long
  · omega
  · exact long

private theorem tail_right_zero {A L : Nat → Nat → Nat}
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L)
    (zero : L 9 9=0) : A 9 9=0 ∧ A 10 9=0 := by
  rcases tail.2 with ⟨a99,_l99,a109,_l108⟩ |
    ⟨_a99,l99,_a109,_l108,_l109⟩
  · exact ⟨a99,a109⟩
  · have impossible : (0 : Nat)=1 := zero.symm.trans l99
    cases impossible

private theorem refinement_zero_anchors {A L H : Nat → Nat → Nat}
    (p : Query22TenthEleventhTailRefinement.Profile A L H)
    (zero : L 9 9=0) :
    L 7 9=1 ∧ L 8 9=1 ∧ L 8 10=1 ∧ A 8 10=9 ∧ H 8 10=1 := by
  rcases p with ⟨_positive,yform,h810,zero_consequence,left⟩
  rcases left with ⟨_Bzero,Cone,_h79,_xform,_eform⟩ |
    ⟨Bone,bone,_jform,_ports,_cases⟩
  · have impossible : (0 : Nat)=1 := zero.symm.trans Cone
    cases impossible
  · exact ⟨Bone,bone,zero_consequence zero,
      by simpa only [zero,bone,Nat.mul_zero,Nat.mul_one,Nat.zero_add] using yform,
      h810.trans bone⟩

def RightCarryZeroProfile (A L H : Nat → Nat → Nat) : Prop :=
  L 7 9=1 ∧ L 8 9=1 ∧ L 8 10=1 ∧ A 8 10=9 ∧ H 8 10=1 ∧
  A 9 9=0 ∧ A 10 9=0 ∧ H 9 9=0 ∧ H 10 9=0 ∧ H 9 10=0 ∧
  A 9 10+L 9 10≤9 ∧ A 10 10=2*A 9 10+L 9 10 ∧
  A 9 10=(A 8 11+1)%10 ∧
  (A 8 11+1=A 9 10 ∨ A 8 11=A 9 10+9)

/-- The right-zero arm has an exact linear odd update and two residue lifts.
All hypotheses use the same arrays; no low10 law is included. -/
theorem right_carry_zero_boundary_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L)
    (profile : Query22TenthEleventhTailRefinement.Profile A L H)
    (boundary : Query22TenthEleventhTailRefinement.EleventhBoundary A L)
    (zero : L 9 9=0) : RightCarryZeroProfile A L H := by
  obtain ⟨Bone,bone,eone,a810,h810⟩ := refinement_zero_anchors profile zero
  obtain ⟨a99,a109⟩ := tail_right_zero tail zero
  have high99 : H 9 9=(A 9 9+H 9 8)/10 :=
    r.high 9 (by decide) 9 (by decide) (by decide)
  have h99 : H 9 9=0 :=
    scalar_high_zero (H 9 8) (H 9 9)
      (r.bounds 9 (by decide) 8).2.2
      (by simpa only [a99,Nat.zero_add] using high99)
  have high109 : H 10 9=(A 10 9+H 10 8)/10 :=
    r.high 10 (by decide) 9 (by decide) (by decide)
  have h109 : H 10 9=0 :=
    scalar_high_zero (H 10 8) (H 10 9)
      (r.bounds 10 (by decide) 8).2.2
      (by simpa only [a109,Nat.zero_add] using high109)
  have low99 : L 9 9=(A 9 10+L 9 10)/10 :=
    r.low 9 (by decide) 9 (by decide) (by decide)
  have odd910 : A 10 10=(A 9 10+L 9 10)%10+(A 9 10+H 9 9)%10 :=
    r.odd 9 (by decide) (by decide) 10 (by decide) (by decide)
  obtain ⟨small,wform⟩ :=
    scalar_odd_zero (A 9 10) (L 9 10) (A 10 10)
      (by simpa only [zero] using low99)
      (by simpa only [h99,Nat.add_zero] using odd910)
  have zsmall : A 9 10≤9 := scalar_le_nine _ _ small
  have high910 : H 9 10=(A 9 10+H 9 9)/10 :=
    r.high 9 (by decide) 10 (by decide) (by decide)
  have h910 : H 9 10=0 :=
    scalar_small_high (A 9 10) (H 9 10) zsmall
      (by simpa only [h99,Nat.add_zero] using high910)
  have bd : A 9 10+1=1+(A 8 11+1)%10 := by
    simpa only [zero,bone,eone,Nat.mul_zero,Nat.zero_add] using boundary.1
  obtain ⟨residue,lifts⟩ :=
    scalar_boundary_lifts (A 8 11) (A 9 10)
      (r.bounds 8 (by decide) 11).1 bd
  exact ⟨Bone,bone,eone,a810,h810,a99,a109,h99,h109,h910,
    small,wform,residue,lifts⟩

/-- The existing overlapping observations supply the Tenth-only profile. -/
theorem observed_right_carry_zero_boundary {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) : RightCarryZeroProfile A L H := by
  have tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L :=
    Query22NinthOverlapTailProfile.ninth_overlap_tail_profile A L H
      r.base.current values.1 inlets.1
      r.base.shifted.base values.2 inlets.2
  obtain ⟨profile,boundary⟩ :=
    Query22TenthEleventhTailRefinement.observed_tenth_eleventh_tail_profile
      r values inlets
  exact right_carry_zero_boundary_core r tail profile boundary zero

/-- One genuinely additional low10 equation removes only the short lift. -/
theorem right_carry_zero_with_low_ten {A L H : Nat → Nat → Nat}
    (p : RightCarryZeroProfile A L H)
    (nextbit : L 8 11≤1)
    (low10 : L 8 10=(A 8 11+L 8 11)/10) :
    A 8 11=A 9 10+9 := by
  rcases p with ⟨_Bone,_bone,eone,_a810,_h810,_a99,_a109,_h99,_h109,_h910,
    small,_wform,_residue,lifts⟩
  exact scalar_long_lift (A 8 11) (A 9 10) (L 8 11) nextbit
    (scalar_le_nine _ _ small)
    (by simpa only [eone] using low10) lifts

/-- The observed adapter retains the added same-witness low10 premise. -/
theorem observed_right_carry_zero_with_low_ten
    {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0)
    (low10 : L 8 10=(A 8 11+L 8 11)/10) :
    A 8 11=A 9 10+9 := by
  exact right_carry_zero_with_low_ten
    (observed_right_carry_zero_boundary r values inlets zero)
    (r.bounds 8 (by decide) 11).2.1 low10

#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.right_carry_zero_boundary_core
#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.right_carry_zero_with_low_ten
#print axioms UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_with_low_ten
end UniformSixRelaxationProbe.Query22TenthRightCarryZeroBoundary
