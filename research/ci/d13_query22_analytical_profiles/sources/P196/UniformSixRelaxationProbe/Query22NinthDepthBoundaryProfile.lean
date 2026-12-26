import P196.UniformSixRelaxationProbe.Query22SeventhEighthProfile
import P196.UniformSixRelaxationProbe.Query22NinthDepthRules

/-! Universal local ninth-depth boundary classification on the SAME24 arrays.
All branch parameters are actual entries of l. The conclusion is necessary,
not a converse existence theorem for any listed arm. No hidden periodic seam,
selected model, low9 law, or high/update10 law is assumed. The coefficient
bound at depth10 is supplied by the original all-depth bounds. -/
namespace UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
open Query22NinthDepthRules

def RowFourNinth (a l h : Nat → Nat → Nat) : Prop :=
  a 4 9=12+4*l 6 7 ∧ h 4 9=1 ∧
  a 5 9=2+4*l 6 7+l 4 9+(a 4 10+1)%10 ∧
  2+4*l 6 7+l 4 9≤a 5 9 ∧ a 5 9≤11+4*l 6 7+l 4 9

def ZeroZeroProfile (a l h : Nat → Nat → Nat) : Prop :=
  a 5 9=2 ∧ l 5 9=0 ∧ a 6 9=4 ∧ a 7 8=9 ∧ l 7 8=0 ∧
  l 4 9=0 ∧ a 4 10=9 ∧ h 5 9=0 ∧ h 6 9=0

def ZeroOneProfile (a l h : Nat → Nat → Nat) : Prop :=
  (a 5 9=5 ∨ a 5 9=6) ∧
  a 6 9=2*a 5 9+l 5 9 ∧ a 7 8+4=a 6 9 ∧ h 5 9=0 ∧ h 6 9=1

def OneZeroProfile (a l h : Nat → Nat → Nat) : Prop :=
  ((((a 5 9=9 ∧ l 5 9=1 ∧ h 5 9=0) ∨
      (a 5 9=14 ∧ l 5 9=1 ∧ h 5 9=1)) ∧
      a 6 9=9 ∧ a 7 8=4 ∧ l 6 9=0 ∧ h 6 9=1)) ∨
  (((a 5 9=10 ∨ a 5 9=11 ∨ (a 5 9=12 ∧ l 5 9=0)) ∧
      a 6 9+20=2*a 5 9+l 5 9 ∧ a 7 8=5+a 6 9 ∧
      h 5 9=1 ∧ h 6 9=0))

def OneOneProfile (a l h : Nat → Nat → Nat) : Prop :=
  ((((a 5 9=9 ∧ l 5 9=1 ∧ h 5 9=0) ∨
      (a 5 9=14 ∧ l 5 9=1 ∧ h 5 9=1)) ∧
      a 6 9=9 ∧ a 7 8=5 ∧ l 6 9=1 ∧ h 6 9=1)) ∨
  (((a 5 9=15 ∨ a 5 9=16) ∧
      a 6 9+20=2*a 5 9+l 5 9 ∧ a 7 8+4=a 6 9 ∧
      h 5 9=1 ∧ h 6 9=1 ∧ (a 5 9=16 → l 4 9=1)))

def NinthBoundaryProfile (a l h : Nat → Nat → Nat) : Prop :=
  RowFourNinth a l h ∧ a 7 8+l 7 8≤9 ∧
  ((l 6 7=0 ∧ l 6 8=0 ∧ ZeroZeroProfile a l h) ∨
   (l 6 7=0 ∧ l 6 8=1 ∧ ZeroOneProfile a l h) ∨
   (l 6 7=1 ∧ l 6 8=0 ∧ OneZeroProfile a l h) ∨
   (l 6 7=1 ∧ l 6 8=1 ∧ OneOneProfile a l h))

private theorem row_four_ninth
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a48 : a 4 8=9) (l48 : l 4 8=1) (h48 : h 4 8=0)
    (a58 : a 5 8=2+4*l 6 7) :
    RowFourNinth a l h := by
  have b49 := r.bounds 4 (by decide) 9
  have bw := (r.bounds 6 (by decide) 7).2.1
  have q48 : l 4 8=(a 4 9+l 4 9)/10 :=
    r.low 4 (by decide) 8 (by decide) (by decide)
  have hh49 : h 4 9=(a 4 9+h 4 8)/10 :=
    r.high 4 (by decide) 9 (by decide) (by decide)
  have e48 : a 5 8=(a 4 8+l 4 8)%10+(a 4 9+h 4 8)%10 :=
    r.even 4 (by decide) (by decide) 8 (by decide) (by decide)
  have e49 : a 5 9=(a 4 9+l 4 9)%10+(a 4 10+h 4 9)%10 :=
    r.even 4 (by decide) (by decide) 9 (by decide) (by decide)
  simp only [l48] at q48
  simp only [a58,a48,l48,h48,Nat.add_zero] at e48
  have bit : l 6 7=0 ∨ l 6 7=1 := by omega
  have ha49 : a 4 9=12+4*l 6 7 := by
    rcases bit with bit | bit <;> omega
  simp only [ha49,h48,Nat.add_zero] at hh49
  have hh49v : h 4 9=1 := by omega
  simp only [ha49,hh49v] at e49
  have he49 : a 5 9=2+4*l 6 7+l 4 9+(a 4 10+1)%10 := by
    rcases bit with bit | bit <;> omega
  exact ⟨ha49,hh49v,he49,by omega,by omega⟩

private theorem zero_zero_local
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a68 : a 6 8=5) (h68 : h 6 8=0)
    (l58 : l 5 8=0) (h58 : h 5 8=0) (v : l 6 8=0)
    (lower : 2+l 4 9≤a 5 9)
    (row4 : a 5 9=2+l 4 9+(a 4 10+1)%10)
    (cbound : a 7 8+l 7 8≤9) :
    ZeroZeroProfile a l h := by
  have b410 := (r.bounds 4 (by decide) 10).1
  have b59 := r.bounds 5 (by decide) 9
  have b69 := r.bounds 6 (by decide) 9
  have q58 : l 5 8=(a 5 9+l 5 9)/10 :=
    r.low 5 (by decide) 8 (by decide) (by decide)
  have q68 : l 6 8=(a 6 9+l 6 9)/10 :=
    r.low 6 (by decide) 8 (by decide) (by decide)
  have hh59 : h 5 9=(a 5 9+h 5 8)/10 :=
    r.high 5 (by decide) 9 (by decide) (by decide)
  have hh69 : h 6 9=(a 6 9+h 6 8)/10 :=
    r.high 6 (by decide) 9 (by decide) (by decide)
  have e68 : a 7 8=(a 6 8+l 6 8)%10+(a 6 9+h 6 8)%10 :=
    r.even 6 (by decide) (by decide) 8 (by decide) (by decide)
  have o59 : a 6 9=(a 5 9+l 5 9)%10+(a 5 9+h 5 8)%10 :=
    r.odd 5 (by decide) (by decide) 9 (by decide) (by decide)
  simp only [l58] at q58
  simp only [v] at q68
  simp only [h58,Nat.add_zero] at hh59 o59
  simp only [h68,Nat.add_zero] at hh69
  simp only [a68,v,h68,Nat.add_zero] at e68
  unfold ZeroZeroProfile
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem zero_one_local
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a68 : a 6 8=5) (h68 : h 6 8=0)
    (l58 : l 5 8=0) (h58 : h 5 8=0) (v : l 6 8=1)
    (cbound : a 7 8+l 7 8≤9) :
    ZeroOneProfile a l h := by
  have b59 := r.bounds 5 (by decide) 9
  have b69 := r.bounds 6 (by decide) 9
  have q58 : l 5 8=(a 5 9+l 5 9)/10 :=
    r.low 5 (by decide) 8 (by decide) (by decide)
  have q68 : l 6 8=(a 6 9+l 6 9)/10 :=
    r.low 6 (by decide) 8 (by decide) (by decide)
  have hh59 : h 5 9=(a 5 9+h 5 8)/10 :=
    r.high 5 (by decide) 9 (by decide) (by decide)
  have hh69 : h 6 9=(a 6 9+h 6 8)/10 :=
    r.high 6 (by decide) 9 (by decide) (by decide)
  have e68 : a 7 8=(a 6 8+l 6 8)%10+(a 6 9+h 6 8)%10 :=
    r.even 6 (by decide) (by decide) 8 (by decide) (by decide)
  have o59 : a 6 9=(a 5 9+l 5 9)%10+(a 5 9+h 5 8)%10 :=
    r.odd 5 (by decide) (by decide) 9 (by decide) (by decide)
  simp only [l58] at q58
  simp only [v] at q68
  simp only [h58,Nat.add_zero] at hh59 o59
  simp only [h68,Nat.add_zero] at hh69
  simp only [a68,v,h68,Nat.add_zero] at e68
  unfold ZeroOneProfile
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem one_zero_local
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a68 : a 6 8=14) (h68 : h 6 8=1)
    (l58 : l 5 8=1) (h58 : h 5 8=0) (v : l 6 8=0)
    (cbound : a 7 8+l 7 8≤9) :
    OneZeroProfile a l h := by
  have b59 := r.bounds 5 (by decide) 9
  have b69 := r.bounds 6 (by decide) 9
  have q58 : l 5 8=(a 5 9+l 5 9)/10 :=
    r.low 5 (by decide) 8 (by decide) (by decide)
  have q68 : l 6 8=(a 6 9+l 6 9)/10 :=
    r.low 6 (by decide) 8 (by decide) (by decide)
  have hh59 : h 5 9=(a 5 9+h 5 8)/10 :=
    r.high 5 (by decide) 9 (by decide) (by decide)
  have hh69 : h 6 9=(a 6 9+h 6 8)/10 :=
    r.high 6 (by decide) 9 (by decide) (by decide)
  have e68 : a 7 8=(a 6 8+l 6 8)%10+(a 6 9+h 6 8)%10 :=
    r.even 6 (by decide) (by decide) 8 (by decide) (by decide)
  have o59 : a 6 9=(a 5 9+l 5 9)%10+(a 5 9+h 5 8)%10 :=
    r.odd 5 (by decide) (by decide) 9 (by decide) (by decide)
  simp only [l58] at q58
  simp only [v] at q68
  simp only [h58,Nat.add_zero] at hh59 o59
  simp only [h68,Nat.add_zero] at hh69
  simp only [a68,v,h68,Nat.add_zero] at e68
  unfold OneZeroProfile
  by_cases hy9 : a 5 9=9
  · left
    refine ⟨Or.inl ⟨hy9,?_,?_⟩,?_,?_,?_,?_⟩ <;> omega
  · have hy10 : 10≤a 5 9 := by omega
    by_cases hq9 : a 6 9=9
    · left
      refine ⟨Or.inr ⟨?_,?_,?_⟩,hq9,?_,?_,?_⟩ <;> omega
    · right
      refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem one_one_local
    (a l h : Nat → Nat → Nat) (r : Rules a l h)
    (a68 : a 6 8=14) (h68 : h 6 8=1)
    (l58 : l 5 8=1) (h58 : h 5 8=0) (v : l 6 8=1)
    (upper : a 5 9≤15+l 4 9)
    (cbound : a 7 8+l 7 8≤9) :
    OneOneProfile a l h := by
  have b49 := (r.bounds 4 (by decide) 9).2.1
  have b59 := r.bounds 5 (by decide) 9
  have b69 := r.bounds 6 (by decide) 9
  have q58 : l 5 8=(a 5 9+l 5 9)/10 :=
    r.low 5 (by decide) 8 (by decide) (by decide)
  have q68 : l 6 8=(a 6 9+l 6 9)/10 :=
    r.low 6 (by decide) 8 (by decide) (by decide)
  have hh59 : h 5 9=(a 5 9+h 5 8)/10 :=
    r.high 5 (by decide) 9 (by decide) (by decide)
  have hh69 : h 6 9=(a 6 9+h 6 8)/10 :=
    r.high 6 (by decide) 9 (by decide) (by decide)
  have e68 : a 7 8=(a 6 8+l 6 8)%10+(a 6 9+h 6 8)%10 :=
    r.even 6 (by decide) (by decide) 8 (by decide) (by decide)
  have o59 : a 6 9=(a 5 9+l 5 9)%10+(a 5 9+h 5 8)%10 :=
    r.odd 5 (by decide) (by decide) 9 (by decide) (by decide)
  simp only [l58] at q58
  simp only [v] at q68
  simp only [h58,Nat.add_zero] at hh59 o59
  simp only [h68,Nat.add_zero] at hh69
  simp only [a68,v,h68,Nat.add_zero] at e68
  unfold OneOneProfile
  by_cases hy9 : a 5 9=9
  · left
    refine ⟨Or.inl ⟨hy9,?_,?_⟩,?_,?_,?_,?_⟩ <;> omega
  · have hy10 : 10≤a 5 9 := by omega
    by_cases hq9 : a 6 9=9
    · left
      refine ⟨Or.inr ⟨?_,?_,?_⟩,hq9,?_,?_,?_⟩ <;> omega
    · right
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · intro hy16
        omega

theorem ninth_depth_boundary_profile (a l h : Nat → Nat → Nat)
    (r : Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    NinthBoundaryProfile a l h := by
  obtain ⟨_,si,ep⟩ :=
    Query22SeventhEighthProfile.seventh_eighth_profile a l h r.base hv hl
  rcases si with ⟨_,_,_,_,l77,_⟩
  rcases ep with ⟨a48,l48,h48,a58,l58,h58,a68,h68⟩
  have row4 := row_four_ninth a l h r a48 l48 h48 a58
  have q77 : l 7 7=(a 7 8+l 7 8)/10 :=
    r.low 7 (by decide) 7 (by decide) (by decide)
  have cbound : a 7 8+l 7 8≤9 := by omega
  have bw := (r.bounds 6 (by decide) 7).2.1
  have bv := (r.bounds 6 (by decide) 8).2.1
  have wb : l 6 7=0 ∨ l 6 7=1 := by omega
  have vb : l 6 8=0 ∨ l 6 8=1 := by omega
  refine ⟨row4,cbound,?_⟩
  rcases wb with hw | hw
  · rcases vb with hvb | hvb
    · exact Or.inl ⟨hw,hvb,
        zero_zero_local a l h r (by omega) (by omega)
          (by omega) h58 hvb
          (by have hh := row4.2.2.2.1; omega)
          (by have hh := row4.2.2.1; omega) cbound⟩
    · exact Or.inr (Or.inl ⟨hw,hvb,
        zero_one_local a l h r (by omega) (by omega)
          (by omega) h58 hvb cbound⟩)
  · rcases vb with hvb | hvb
    · exact Or.inr (Or.inr (Or.inl ⟨hw,hvb,
        one_zero_local a l h r (by omega) (by omega)
          (by omega) h58 hvb cbound⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hw,hvb,
        one_one_local a l h r (by omega) (by omega)
          (by omega) h58 hvb
          (by have hh := row4.2.2.2.2; omega) cbound⟩))

#print axioms UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
end UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile
