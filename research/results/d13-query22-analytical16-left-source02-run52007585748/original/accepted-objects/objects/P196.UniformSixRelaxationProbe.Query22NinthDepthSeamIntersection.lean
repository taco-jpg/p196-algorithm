import P196.UniformSixRelaxationProbe.Query22RowsSevenTenSeam

/-! Necessary intersection of the same-array Ninth boundary and the
cross-lap sixth seam. The second of the four old seam tuples is impossible.
All remaining w/v arms below are retained as necessary alternatives only.
The new argument uses low8 at rows7 and8, and low7 at row9. It uses no low9,
no high/update10 law, no selected hidden model and no periodic identification.
The old full boundary profile is retained in the public conclusion. -/
namespace UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection
open Query22NinthDepthBoundaryProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem c5_next_ninth_le_ten
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l)
    (hc5 : a 7 8=5) :
    a 7 9≤10 := by
  have boundary := ninth_depth_boundary_profile a l h r hv hl
  unfold NinthBoundaryProfile at boundary
  rcases boundary with ⟨_,_,hcases⟩
  have bl69 : l 6 9≤1 := (r.bounds 6 (by decide) 9).2.1
  have e69 : a 7 9=(a 6 9+l 6 9)%10+(a 6 10+h 6 9)%10 :=
    r.even 6 (by decide) (by decide) 9 (by decide) (by decide)
  rcases hcases with h00 | h01 | h10 | h11
  · rcases h00 with ⟨_,_,profile⟩
    have hc9 : a 7 8=9 := profile.2.2.2.1
    omega
  · rcases h01 with ⟨_,_,profile⟩
    rcases profile with ⟨hy,hq,hc,_,_⟩
    rcases hy with hy | hy <;> omega
  · rcases h10 with ⟨_,_,profile⟩
    rcases profile with exceptional | ordinary
    · rcases exceptional with ⟨_,_,hc4,_,_⟩
      omega
    · rcases ordinary with ⟨_,_,hc,_,hh69⟩
      have hq0 : a 6 9=0 := by omega
      rw [hq0,hh69] at e69
      simp only [Nat.zero_add,Nat.add_zero] at e69
      omega
  · rcases h11 with ⟨_,_,profile⟩
    rcases profile with exceptional | ordinary
    · rcases exceptional with ⟨_,hq9,_,hm1,hh69⟩
      rw [hq9,hm1,hh69] at e69
      omega
    · rcases ordinary with ⟨hy,hq,hc,_,_,_⟩
      rcases hy with hy | hy <;> omega

/-- The short next coefficient is incompatible with inlet one at c=5
and the downstream inlet one. The row9 equation below has depth7. -/
private theorem short_c5_one_tail_zero
    (d e k f v z g rho : Nat)
    (hd : d≤10) (he : e≤1) (hf : f≤1) (hg : g≤1)
    (low7 : 1=(d+e)/10)
    (odd7 : k=(d+e)%10+d%10)
    (low8 : v=(k+f)/10)
    (even8 : z=(12+v)%10+(k+1)%10)
    (low9row : rho=(z+g)/10) :
    rho=0 := by
  by_cases hd9 : d=9
  · have he1 : e=1 := by omega
    rw [hd9,he1] at odd7
    have hk9 : k=9 := by omega
    rw [hk9] at low8 even8
    have hvf : v=f := by omega
    rw [hvf] at even8
    have hz : z=2+f := by omega
    omega
  · have hd10 : d=10 := by omega
    rw [hd10] at odd7
    have hke : k=e := by omega
    rw [hke] at low8 even8
    have hv0 : v=0 := by omega
    rw [hv0] at even8
    have hz : z=3+e := by omega
    omega

private theorem c5_one_inlet_excluded
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l)
    (hc5 : a 7 8=5) (hu1 : l 7 8=1) (hr1 : l 9 7=1) :
    False := by
  have hd := c5_next_ninth_le_ten a l h r hv hl hc5
  obtain ⟨_,cs,_,_⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity a l h r.base hv hl
  rcases cs with ⟨_,_,a76,a86,_,_,_,_⟩
  obtain ⟨sc,_,_⟩ :=
    Query22SeventhEighthProfile.seventh_eighth_profile a l h r.base hv hl
  rcases sc with ⟨_,_,_,a77,a87⟩
  have bh75 : h 7 5≤1 := (r.bounds 7 (by decide) 5).2.2
  have hh76 : h 7 6=(a 7 6+h 7 5)/10 :=
    r.high 7 (by decide) 6 (by decide) (by decide)
  have h76 : h 7 6=1 := by omega
  have hh77 : h 7 7=(a 7 7+h 7 6)/10 :=
    r.high 7 (by decide) 7 (by decide) (by decide)
  have h77 : h 7 7=1 := by omega
  have hh78 : h 7 8=(a 7 8+h 7 7)/10 :=
    r.high 7 (by decide) 8 (by decide) (by decide)
  rw [hc5,h77] at hh78
  have h78 : h 7 8=0 := by omega
  have bh85 : h 8 5≤1 := (r.bounds 8 (by decide) 5).2.2
  have hh86 : h 8 6=(a 8 6+h 8 5)/10 :=
    r.high 8 (by decide) 6 (by decide) (by decide)
  have h86 : h 8 6=0 := by omega
  have hh87 : h 8 7=(a 8 7+h 8 6)/10 :=
    r.high 8 (by decide) 7 (by decide) (by decide)
  have h87 : h 8 7=0 := by omega
  have o78 : a 8 8=(a 7 8+l 7 8)%10+(a 7 8+h 7 7)%10 :=
    r.odd 7 (by decide) (by decide) 8 (by decide) (by decide)
  rw [hc5,hu1,h77] at o78
  have a88 : a 8 8=12 := by omega
  have hh88 : h 8 8=(a 8 8+h 8 7)/10 :=
    r.high 8 (by decide) 8 (by decide) (by decide)
  rw [a88,h87] at hh88
  have h88 : h 8 8=1 := by omega
  have q78 : l 7 8=(a 7 9+l 7 9)/10 :=
    r.low 7 (by decide) 8 (by decide) (by decide)
  rw [hu1] at q78
  have o79 : a 8 9=(a 7 9+l 7 9)%10+(a 7 9+h 7 8)%10 :=
    r.odd 7 (by decide) (by decide) 9 (by decide) (by decide)
  rw [h78] at o79
  simp only [Nat.add_zero] at o79
  have q88 : l 8 8=(a 8 9+l 8 9)/10 :=
    r.low 8 (by decide) 8 (by decide) (by decide)
  have e88 : a 9 8=(a 8 8+l 8 8)%10+(a 8 9+h 8 8)%10 :=
    r.even 8 (by decide) (by decide) 8 (by decide) (by decide)
  rw [a88,h88] at e88
  have q97 : l 9 7=(a 9 8+l 9 8)/10 :=
    r.low 9 (by decide) 7 (by decide) (by decide)
  have hr0 := short_c5_one_tail_zero
    (a 7 9) (l 7 9) (a 8 9) (l 8 9) (l 8 8)
    (a 9 8) (l 9 8) (l 9 7)
    hd (r.bounds 7 (by decide) 9).2.1
    (r.bounds 8 (by decide) 9).2.1
    (r.bounds 9 (by decide) 8).2.1
    q78 o79 q88 e88 q97
  omega

def ThreeBranches (a l : Nat → Nat → Nat) : Prop :=
  (a 7 8=5 ∧ l 7 8=0 ∧ a 9 7=1 ∧ l 9 7=1 ∧ l 14 4=0) ∨
  (a 7 8=7 ∧ l 7 8=1 ∧ a 9 7=6 ∧ l 9 7=0 ∧ l 14 4=0) ∨
  (a 7 8=8 ∧ l 7 8=0 ∧ a 9 7=7 ∧ l 9 7=0 ∧ l 14 4=1)

theorem seam_three_branches
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    ThreeBranches a l := by
  have four := Query22RowsSevenTenSeam.actual_four_branches a l h r hv hl
  unfold Query22RowsSevenTenSeam.FourBranches at four
  unfold ThreeBranches
  rcases four with h5 | excluded | h7 | h8
  · exact Or.inl h5
  · rcases excluded with ⟨hc,hu,_,hr,_⟩
    exact False.elim (c5_one_inlet_excluded a l h r hv hl hc hu hr)
  · exact Or.inr (Or.inl h7)
  · exact Or.inr (Or.inr h8)

def ZeroOneCases (a l : Nat → Nat → Nat) : Prop :=
  (a 5 9=5 ∧ l 5 9=1 ∧ a 6 9=11 ∧ a 7 8=7) ∨
  (a 5 9=6 ∧ l 5 9=0 ∧ a 6 9=12 ∧ a 7 8=8)

def OneZeroCases (a l : Nat → Nat → Nat) : Prop :=
  (a 5 9=10 ∧ l 5 9=0 ∧ a 6 9=0 ∧ a 7 8=5) ∨
  (a 5 9=11 ∧ l 5 9=0 ∧ a 6 9=2 ∧ a 7 8=7) ∨
  (a 5 9=11 ∧ l 5 9=1 ∧ a 6 9=3 ∧ a 7 8=8)

def OneOneCases (a l h : Nat → Nat → Nat) : Prop :=
  ((((a 5 9=9 ∧ l 5 9=1 ∧ h 5 9=0) ∨
      (a 5 9=14 ∧ l 5 9=1 ∧ h 5 9=1)) ∧
      a 6 9=9 ∧ a 7 8=5 ∧ l 6 9=1 ∧ h 6 9=1)) ∨
  (a 5 9=15 ∧ l 5 9=1 ∧ a 6 9=11 ∧ a 7 8=7 ∧ h 5 9=1 ∧ h 6 9=1) ∨
  (a 5 9=16 ∧ l 5 9=0 ∧ a 6 9=12 ∧ a 7 8=8 ∧
    h 5 9=1 ∧ h 6 9=1 ∧ l 4 9=1 ∧ (a 4 10=8 ∨ a 4 10=18))

def BoundarySeamProfile (a l h : Nat → Nat → Nat) : Prop :=
  NinthBoundaryProfile a l h ∧ ThreeBranches a l ∧
  ((l 6 7=0 ∧ l 6 8=1 ∧ ZeroOneCases a l ∧ h 5 9=0 ∧ h 6 9=1) ∨
   (l 6 7=1 ∧ l 6 8=0 ∧ OneZeroCases a l ∧ h 5 9=1 ∧ h 6 9=0) ∨
   (l 6 7=1 ∧ l 6 8=1 ∧ OneOneCases a l h))

theorem ninth_boundary_seam_profile
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    BoundarySeamProfile a l h := by
  have original := ninth_depth_boundary_profile a l h r hv hl
  have branches := seam_three_branches a l h r hv hl
  have bl59 : l 5 9≤1 := (r.bounds 5 (by decide) 9).2.1
  have b410 : a 4 10≤18 := (r.bounds 4 (by decide) 10).1
  have row4 := original.1
  have hcases := original.2.2
  unfold BoundarySeamProfile
  refine ⟨original,branches,?_⟩
  rcases hcases with h00 | h01 | h10 | h11
  · rcases h00 with ⟨_,_,profile⟩
    have hc9 : a 7 8=9 := profile.2.2.2.1
    unfold ThreeBranches at branches
    rcases branches with h5 | h7 | h8
    · have hc := h5.1
      omega
    · have hc := h7.1
      omega
    · have hc := h8.1
      omega
  · rcases h01 with ⟨hw,hv1,profile⟩
    rcases profile with ⟨hy,hq,hc,hh5,hh6⟩
    refine Or.inl ⟨hw,hv1,?_,hh5,hh6⟩
    unfold ZeroOneCases
    unfold ThreeBranches at branches
    rcases branches with h5 | h7 | h8
    · have hc5 := h5.1
      exfalso
      rcases hy with hy | hy <;> omega
    · have hc7 := h7.1
      left
      exact ⟨by rcases hy with hy | hy <;> omega,
        by rcases hy with hy | hy <;> omega,
        by omega,hc7⟩
    · have hc8 := h8.1
      right
      exact ⟨by rcases hy with hy | hy <;> omega,
        by rcases hy with hy | hy <;> omega,
        by omega,hc8⟩
  · rcases h10 with ⟨hw,hv0,profile⟩
    rcases profile with exceptional | ordinary
    · rcases exceptional with ⟨_,_,hc4,_,_⟩
      unfold ThreeBranches at branches
      rcases branches with h5 | h7 | h8
      · have hc := h5.1
        omega
      · have hc := h7.1
        omega
      · have hc := h8.1
        omega
    · rcases ordinary with ⟨_,hq,hc,hh5,hh6⟩
      refine Or.inr (Or.inl ⟨hw,hv0,?_,hh5,hh6⟩)
      unfold OneZeroCases
      unfold ThreeBranches at branches
      rcases branches with h5 | h7 | h8
      · have hc5 := h5.1
        exact Or.inl ⟨by omega,by omega,by omega,hc5⟩
      · have hc7 := h7.1
        exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hc7⟩)
      · have hc8 := h8.1
        exact Or.inr (Or.inr ⟨by omega,by omega,by omega,hc8⟩)
  · rcases h11 with ⟨hw,hv1,profile⟩
    refine Or.inr (Or.inr ⟨hw,hv1,?_⟩)
    unfold OneOneCases
    rcases profile with exceptional | ordinary
    · exact Or.inl exceptional
    · rcases ordinary with ⟨hy,hq,hc,hh5,hh6,if16⟩
      unfold ThreeBranches at branches
      rcases branches with h5 | h7 | h8
      · have hc5 := h5.1
        exfalso
        rcases hy with hy | hy <;> omega
      · have hc7 := h7.1
        exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hc7,hh5,hh6⟩)
      · have hc8 := h8.1
        have hy16 : a 5 9=16 := by omega
        have ha49 : l 4 9=1 := if16 hy16
        have e4 : a 5 9=2+4*l 6 7+l 4 9+(a 4 10+1)%10 := row4.2.2.1
        rw [hy16,hw,ha49] at e4
        have tail : a 4 10=8 ∨ a 4 10=18 := by omega
        exact Or.inr (Or.inr ⟨hy16,by omega,by omega,hc8,hh5,hh6,ha49,tail⟩)

#print axioms UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection.seam_three_branches
#print axioms UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection.ninth_boundary_seam_profile
end UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection
