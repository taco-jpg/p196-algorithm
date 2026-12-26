import P196.UniformSixRelaxationProbe.Query22TenthObservedTailBoundary

/-! Further necessary depth10/depth11 boundary values on SAME observed arrays.
The simultaneous-zero carry case is reused from the preceding source.
Every remaining carry arm and the coefficient9 exception are retained.
Depth11 appears only as the second coefficient of an even depth10 update:
no low10, high11, update11 or hidden time-period law is assumed. -/
namespace UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement
open Query22ThirdObservedLapTenthRules
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem scalar_high_seven (p q : Nat) (hp : p≤1)
    (high : q=(7+p)/10) : q=0 := by
  omega

private theorem scalar_high_sixteen (p q : Nat) (hp : p≤1)
    (high : q=(16+p)/10) : q=1 := by
  omega

private theorem scalar_tail_high (j b q : Nat)
    (high : q=j/10)
    (choices : (b=0 ∧ j=10) ∨ (b=1 ∧ (j=9 ∨ j=14))) :
    (b=0 → q=1) ∧ (b=1 → j=9+5*q) := by
  rcases choices with ⟨hb,hj⟩ | ⟨hb,hj⟩
  · rw [hj] at high
    constructor <;> intro h <;> omega
  · rcases hj with hj | hj
    · rw [hj] at high
      constructor <;> intro h <;> omega
    · rw [hj] at high
      constructor <;> intro h <;> omega

private theorem scalar_high_nine_bit (b q : Nat) (hb : b≤1)
    (high : q=(9*b+1)/10) : q=b := by
  omega

private theorem scalar_row_eight_output (B C b e y : Nat)
    (hB : B≤1) (hC : C≤1) (hb : b≤1) (he : e≤1) (hy : y≤18)
    (positive : 1≤B+C) (order : B≤b)
    (low : b=(y+e)/10)
    (step : 4*C=(9*B+b)%10+(y+B)%10) :
    y=4*C+9*b ∧ (C=0 → b=1 ∧ e=1) := by
  by_cases Bzero : B=0
  · have Cone : C=1 := by omega
    have step' : 4*C=b%10+y%10 := by
      simpa only [Bzero,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using step
    have bmod : b%10=b := Nat.mod_eq_of_lt (by omega)
    rw [bmod] at step'
    constructor
    · omega
    · intro Czero
      omega
  · have Bone : B=1 := by omega
    have bone : b=1 := by omega
    rw [Bone,bone] at step
    rw [bone] at low
    have yform : y=9+4*C := by omega
    constructor
    · omega
    · intro Czero
      exact ⟨bone,by omega⟩

private theorem scalar_row_eight_high (B C b y q : Nat)
    (hB : B≤1) (hC : C≤1) (hb : b≤1)
    (positive : 1≤B+C) (order : B≤b)
    (yform : y=4*C+9*b)
    (high : q=(y+B)/10) : q=b := by
  by_cases bzero : b=0
  · have Bzero : B=0 := by omega
    have Cone : C=1 := by omega
    omega
  · have bone : b=1 := by omega
    by_cases Czero : C=0
    · have Bone : B=1 := by omega
      omega
    · have Cone : C=1 := by omega
      omega

private theorem scalar_left_zero (b x e q y : Nat)
    (hb : b≤1) (he : e≤1)
    (low : 0=(x+e)/10) (high : q=(x+1)/10)
    (balance : y+10*q=2*x+e+1) (out : y=4+9*b) :
    x=1+5*b ∧ e+b=1 := by
  have sum_bound : x+e≤9 := by omega
  have xsmall : x≤8 := by
    by_cases xnine : x=9
    · have ezero : e=0 := by omega
      have qone : q=1 := by omega
      omega
    · omega
  have qzero : q=0 := by omega
  by_cases bzero : b=0
  · exact ⟨by omega,by omega⟩
  · have bone : b=1 := by omega
    exact ⟨by omega,by omega⟩

private theorem scalar_left_one (C x e p q y : Nat)
    (he : e≤1) (hp : p≤1)
    (profile : Query22TenthCarryCompatibility.CarryBoundary x 1 e p q)
    (balance : y+10*(1+q)=2*x+e+p) (out : y=9+4*C) :
    e+p=1 ∧ ((C=0 ∧ x=9 ∧ p=0) ∨ x=14+2*C) := by
  rcases profile with ⟨_hx,hzero,_hq⟩ | ⟨xnine,hone,hq⟩ | ⟨_hx,_hb,hq⟩
  · omega
  · have Czero : C=0 := by omega
    have pzero : p=0 := by omega
    exact ⟨by omega,Or.inl ⟨Czero,xnine,pzero⟩⟩
  · have ports : e+p=1 := by omega
    exact ⟨ports,Or.inr (by omega)⟩

private theorem scalar_even_balance (y e b s q z : Nat)
    (low : b=(y+e)/10)
    (step : z=(y+e)%10+(s+q)%10) :
    z+10*b=y+e+(s+q)%10 := by
  omega

private theorem scalar_cancel_boundary (z b C e s : Nat)
    (balance : z+10*b=4*C+9*b+e+(s+b)%10) :
    z+b=4*C+e+(s+b)%10 := by
  omega

private theorem scalar_inner_lower (s e b z : Nat)
    (he : e≤1) (hz : 9≤z)
    (balance : z+b=4+e+(s+b)%10) :
    5≤s+e ∧ 4≤s := by
  have remainder_bound : (s+b)%10≤s+b := Nat.mod_le _ _
  constructor <;> omega

private theorem scalar_nonzero_bit (b : Nat) (hb : b≤1)
    (hn : b≠0) : b=1 := by
  omega

private theorem tail_anchors {A L : Nat → Nat → Nat}
    (tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L) :
    A 8 9=9*L 7 9 ∧ A 9 9=4*L 9 9 ∧ L 7 9≤L 8 9 ∧
    ((L 7 9=0 ∧ A 7 9=10) ∨
      (L 7 9=1 ∧ (A 7 9=9 ∨ A 7 9=14))) := by
  rcases tail with ⟨seven,nine⟩
  have left :
      A 8 9=9*L 7 9 ∧ L 7 9≤L 8 9 ∧
      ((L 7 9=0 ∧ A 7 9=10) ∨
        (L 7 9=1 ∧ (A 7 9=9 ∨ A 7 9=14))) := by
    rcases seven with ⟨a79,l79,a89,_⟩ |
      ⟨a79,l79,a89,_,l89⟩ | ⟨a79,l79,a89,_,l89⟩
    · exact ⟨by simpa only [l79,Nat.mul_zero] using a89,
        by simpa only [l79] using (Nat.zero_le (L 8 9)),
        Or.inl ⟨l79,a79⟩⟩
    · exact ⟨by simpa only [l79,Nat.mul_one] using a89,
        by simpa only [l79,l89] using (Nat.le_refl 1),
        Or.inr ⟨l79,Or.inl a79⟩⟩
    · exact ⟨by simpa only [l79,Nat.mul_one] using a89,
        by simpa only [l79,l89] using (Nat.le_refl 1),
        Or.inr ⟨l79,Or.inr a79⟩⟩
  have right : A 9 9=4*L 9 9 := by
    rcases nine with ⟨a99,l99,_,_⟩ | ⟨a99,l99,_,_,_⟩
    · simpa only [l99,Nat.mul_zero] using a99
    · simpa only [l99,Nat.mul_one] using a99
  exact ⟨left.1,right,left.2.1,left.2.2⟩

def LeftCases (A L H : Nat → Nat → Nat) : Prop :=
  (L 7 9=0 ∧ L 9 9=1 ∧ H 7 9=1 ∧
    A 7 10=1+5*L 8 9 ∧ L 7 10+L 8 9=1) ∨
  (L 7 9=1 ∧ L 8 9=1 ∧ A 7 9=9+5*H 7 9 ∧
    L 7 10+H 7 9=1 ∧
    ((L 9 9=0 ∧ A 7 10=9 ∧ H 7 9=0) ∨
      A 7 10=14+2*L 9 9))

def Profile (A L H : Nat → Nat → Nat) : Prop :=
  1≤L 7 9+L 9 9 ∧
  A 8 10=4*L 9 9+9*L 8 9 ∧ H 8 10=L 8 9 ∧
  (L 9 9=0 → L 8 10=1) ∧ LeftCases A L H

def EleventhBoundary (A L : Nat → Nat → Nat) : Prop :=
  A 9 10+L 8 9=4*L 9 9+L 8 10+(A 8 11+L 8 9)%10 ∧
  (L 9 9=1 → 5≤A 8 11+L 8 10 ∧ 4≤A 8 11)

/-- Complete necessary left-tail refinement, retaining the coefficient9 arm. -/
theorem tenth_tail_refinement_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (seam : Query22NinthOverlapSeamRigidity.OverlapSeamProfile A L) :
    Profile A L H := by
  have tail : Query22NinthOverlapTailProfile.OverlapTailProfile A L :=
    Query22NinthOverlapTailProfile.ninth_overlap_tail_profile_core
      A L H r.base.current seam
  have prior : Query22TenthObservedTailBoundary.Boundary A L :=
    Query22TenthObservedTailBoundary.tenth_tail_boundary_core r tail
  have positive : 1≤L 7 9+L 9 9 := prior.1
  obtain ⟨a89,a99,order,choices⟩ := tail_anchors tail
  rcases seam with ⟨tuple,_,_,_,_,eighth⟩
  rcases tuple with ⟨a78,_,_,_,_⟩
  rcases eighth with ⟨a88,_,_,_,_,_,_,_,_,_⟩
  have Bbit : L 7 9≤1 := (r.bounds 7 (by decide) 9).2.1
  have Cbit : L 9 9≤1 := (r.bounds 9 (by decide) 9).2.1
  have bbit : L 8 9≤1 := (r.bounds 8 (by decide) 9).2.1
  have ebit : L 8 10≤1 := (r.bounds 8 (by decide) 10).2.1
  have ybound : A 8 10≤18 := (r.bounds 8 (by decide) 10).1
  have Ebit : L 7 10≤1 := (r.bounds 7 (by decide) 10).2.1
  have pbit : H 7 9≤1 := (r.bounds 7 (by decide) 9).2.2
  have hh78 : H 7 8=(A 7 8+H 7 7)/10 :=
    r.high 7 (by decide) 8 (by decide) (by decide)
  have h78 : H 7 8=0 :=
    scalar_high_seven (H 7 7) (H 7 8)
      (r.bounds 7 (by decide) 7).2.2
      (by simpa only [a78] using hh78)
  have hh88 : H 8 8=(A 8 8+H 8 7)/10 :=
    r.high 8 (by decide) 8 (by decide) (by decide)
  have h88 : H 8 8=1 :=
    scalar_high_sixteen (H 8 7) (H 8 8)
      (r.bounds 8 (by decide) 7).2.2
      (by simpa only [a88] using hh88)
  have hh79 : H 7 9=(A 7 9+H 7 8)/10 :=
    r.high 7 (by decide) 9 (by decide) (by decide)
  have high_cases :
      (L 7 9=0 → H 7 9=1) ∧
      (L 7 9=1 → A 7 9=9+5*H 7 9) :=
    scalar_tail_high (A 7 9) (L 7 9) (H 7 9)
      (by simpa only [h78,Nat.add_zero] using hh79) choices
  have hh89 : H 8 9=(A 8 9+H 8 8)/10 :=
    r.high 8 (by decide) 9 (by decide) (by decide)
  have h89 : H 8 9=L 7 9 :=
    scalar_high_nine_bit (L 7 9) (H 8 9) Bbit
      (by simpa only [a89,h88] using hh89)
  have low89 : L 8 9=(A 8 10+L 8 10)/10 :=
    r.low 8 (by decide) 9 (by decide) (by decide)
  have even89 : A 9 9=(A 8 9+L 8 9)%10+(A 8 10+H 8 9)%10 :=
    r.even 8 (by decide) (by decide) 9 (by decide) (by decide)
  obtain ⟨yform,zero_consequence⟩ :=
    scalar_row_eight_output (L 7 9) (L 9 9) (L 8 9) (L 8 10) (A 8 10)
      Bbit Cbit bbit ebit ybound positive order low89
      (by simpa only [a99,a89,h89] using even89)
  have hh810 : H 8 10=(A 8 10+H 8 9)/10 :=
    r.high 8 (by decide) 10 (by decide) (by decide)
  have h810 : H 8 10=L 8 9 :=
    scalar_row_eight_high (L 7 9) (L 9 9) (L 8 9) (A 8 10) (H 8 10)
      Bbit Cbit bbit positive order yform
      (by simpa only [h89] using hh810)
  have balance7 : A 8 10+10*(L 7 9+H 7 10)=
      2*A 7 10+L 7 10+H 7 9 :=
    Query22TenthCarryCompatibility.tenth_odd_balance
      r 7 (by decide) (by decide)
  have left : LeftCases A L H := by
    by_cases Bzero : L 7 9=0
    · have Cone : L 9 9=1 :=
        Nat.le_antisymm Cbit
          (by simpa only [Bzero,Nat.zero_add] using positive)
      have h79one : H 7 9=1 := high_cases.1 Bzero
      have low79 : L 7 9=(A 7 10+L 7 10)/10 :=
        r.low 7 (by decide) 9 (by decide) (by decide)
      have hh710 : H 7 10=(A 7 10+H 7 9)/10 :=
        r.high 7 (by decide) 10 (by decide) (by decide)
      obtain ⟨xform,eform⟩ :=
        scalar_left_zero (L 8 9) (A 7 10) (L 7 10) (H 7 10) (A 8 10)
          bbit Ebit
          (by simpa only [Bzero] using low79)
          (by simpa only [h79one] using hh710)
          (by simpa only [Bzero,h79one,Nat.zero_add] using balance7)
          (by simpa only [Cone,Nat.mul_one] using yform)
      exact Or.inl ⟨Bzero,Cone,h79one,xform,eform⟩
    · have Bone : L 7 9=1 := scalar_nonzero_bit _ Bbit Bzero
      have bone : L 8 9=1 :=
        Nat.le_antisymm bbit (by simpa only [Bone] using order)
      have jform : A 7 9=9+5*H 7 9 := high_cases.2 Bone
      have cp : Query22TenthCarryCompatibility.CarryBoundary
          (A 7 10) 1 (L 7 10) (H 7 9) (H 7 10) := by
        simpa only [Bone] using
          (Query22TenthCarryCompatibility.tenth_carry_profile r 7 (by decide))
      have out' : A 8 10=4*L 9 9+9 := by
        simpa only [bone,Nat.mul_one] using yform
      have out : A 8 10=9+4*L 9 9 := out'.trans (Nat.add_comm _ _)
      obtain ⟨ports,xcase⟩ :=
        scalar_left_one (L 9 9) (A 7 10) (L 7 10) (H 7 9) (H 7 10) (A 8 10)
          Ebit pbit cp (by simpa only [Bone] using balance7) out
      exact Or.inr ⟨Bone,bone,jform,ports,xcase⟩
  exact ⟨positive,yform,h810,(fun h => (zero_consequence h).2),left⟩

/-- Depth11 enters only through the already available even depth10 update. -/
theorem eleventh_tail_boundary_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : Profile A L H) :
    EleventhBoundary A L := by
  rcases p with ⟨_positive,yform,h810,_zero,_left⟩
  have low89 : L 8 9=(A 8 10+L 8 10)/10 :=
    r.low 8 (by decide) 9 (by decide) (by decide)
  have even810 : A 9 10=(A 8 10+L 8 10)%10+(A 8 11+H 8 10)%10 :=
    r.even 8 (by decide) (by decide) 10 (by decide) (by decide)
  have balance : A 9 10+10*L 8 9=
      A 8 10+L 8 10+(A 8 11+H 8 10)%10 :=
    scalar_even_balance _ _ _ _ _ _ low89 even810
  have boundary : A 9 10+L 8 9=
      4*L 9 9+L 8 10+(A 8 11+L 8 9)%10 :=
    scalar_cancel_boundary _ _ _ _ _
      (by simpa only [yform,h810] using balance)
  refine ⟨boundary,?_⟩
  intro Cone
  have hz : 9≤A 9 10 :=
    Query22TenthCarryCompatibility.low_nine_one_forces_tenth_at_least_nine
      r 9 (by decide) Cone
  exact scalar_inner_lower _ _ _ _
    (r.bounds 8 (by decide) 10).2.1 hz
    (by simpa only [Cone,Nat.mul_one] using boundary)

/-- The actual overlapping observed windows supply all profile premises.
No hidden equality between the two windows is required. -/
theorem observed_tenth_eleventh_tail_profile {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L) :
    Profile A L H ∧ EleventhBoundary A L := by
  have seam : Query22NinthOverlapSeamRigidity.OverlapSeamProfile A L :=
    Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity A L H
      r.base.current values.1 inlets.1
      r.base.shifted.base values.2 inlets.2
  have p : Profile A L H := tenth_tail_refinement_core r seam
  exact ⟨p,eleventh_tail_boundary_core r p⟩

#print axioms UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement.tenth_tail_refinement_core
#print axioms UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement.eleventh_tail_boundary_core
#print axioms UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement.observed_tenth_eleventh_tail_profile
end UniformSixRelaxationProbe.Query22TenthEleventhTailRefinement
