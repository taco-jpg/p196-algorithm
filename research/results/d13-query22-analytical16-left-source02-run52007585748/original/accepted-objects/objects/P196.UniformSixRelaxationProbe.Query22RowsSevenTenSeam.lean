import P196.UniformSixRelaxationProbe.Query22RowsSevenTenScalar
import P196.UniformSixRelaxationProbe.Query22NinthDepthRules
import P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile
import P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity

/-! Necessary downstream branches on the SAME observed arrays.
The seam is supplied by seam_sixth_profile, never assumed periodic.
The zero-zero exclusion uses NinthBoundaryProfile under the full NinthRules:
its depth-eight low laws are not supplied by old24 Rules alone.
No converse, selected hidden witness, or physical realization is asserted. -/
namespace UniformSixRelaxationProbe.Query22RowsSevenTenSeam
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def FourBranches (a l : Nat → Nat → Nat) : Prop :=
  (a 7 8=5 ∧ l 7 8=0 ∧ a 9 7=1 ∧ l 9 7=1 ∧ l 14 4=0) ∨
  (a 7 8=5 ∧ l 7 8=1 ∧ a 9 7=2 ∧ l 9 7=1 ∧ l 14 4=1) ∨
  (a 7 8=7 ∧ l 7 8=1 ∧ a 9 7=6 ∧ l 9 7=0 ∧ l 14 4=0) ∨
  (a 7 8=8 ∧ l 7 8=0 ∧ a 9 7=7 ∧ l 9 7=0 ∧ l 14 4=1)

theorem actual_four_branches
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    FourBranches a l := by
  obtain ⟨_,cs,ls,_⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity a l h r.base hv hl
  rcases cs with ⟨_,_,a76,a86,a96,a106,_,_⟩
  rcases ls with ⟨_,_,_,l96,_,_,_,_,_⟩
  obtain ⟨sc,si,_⟩ :=
    Query22SeventhEighthProfile.seventh_eighth_profile a l h r.base hv hl
  rcases sc with ⟨_,_,_,a77,a87⟩
  rcases si with ⟨_,_,_,_,l77,l87⟩
  have seam : a 11 6=6+2*l 14 4 :=
    (Query22SeamSixthRigidity.seam_sixth_profile a l h r.base hv hl).2.1

  have bh75 : h 7 5≤1 := (r.bounds 7 (by decide) 5).2.2
  have hh76 : h 7 6=(a 7 6+h 7 5)/10 :=
    r.high 7 (by decide) 6 (by decide) (by decide)
  have h76 : h 7 6=1 := by omega
  have hh77 : h 7 7=(a 7 7+h 7 6)/10 :=
    r.high 7 (by decide) 7 (by decide) (by decide)
  have h77 : h 7 7=1 := by omega
  have bh85 : h 8 5≤1 := (r.bounds 8 (by decide) 5).2.2
  have hh86 : h 8 6=(a 8 6+h 8 5)/10 :=
    r.high 8 (by decide) 6 (by decide) (by decide)
  have h86 : h 8 6=0 := by omega
  have hh87 : h 8 7=(a 8 7+h 8 6)/10 :=
    r.high 8 (by decide) 7 (by decide) (by decide)
  have h87 : h 8 7=0 := by omega
  have bh95 : h 9 5≤1 := (r.bounds 9 (by decide) 5).2.2
  have hh96 : h 9 6=(a 9 6+h 9 5)/10 :=
    r.high 9 (by decide) 6 (by decide) (by decide)
  have h96 : h 9 6=1 := by omega
  have bh105 : h 10 5≤1 := (r.bounds 10 (by decide) 5).2.2
  have hh106 : h 10 6=(a 10 6+h 10 5)/10 :=
    r.high 10 (by decide) 6 (by decide) (by decide)
  have h106 : h 10 6=0 := by omega

  have q77 : l 7 7=(a 7 8+l 7 8)/10 :=
    r.low 7 (by decide) 7 (by decide) (by decide)
  have hcu : a 7 8+l 7 8≤9 := by omega
  have o78 : a 8 8=(a 7 8+l 7 8)%10+(a 7 8+h 7 7)%10 :=
    r.odd 7 (by decide) (by decide) 8 (by decide) (by decide)
  have hb : a 8 8=(a 7 8+l 7 8)%10+(a 7 8+1)%10 := by omega
  have q87 : l 8 7=(a 8 8+l 8 8)/10 :=
    r.low 8 (by decide) 7 (by decide) (by decide)
  have hvlow : (a 8 8+l 8 8)/10=1 := by omega
  have e87 : a 9 7=(a 8 7+l 8 7)%10+(a 8 8+h 8 7)%10 :=
    r.even 8 (by decide) (by decide) 7 (by decide) (by decide)
  have hx : a 9 7=a 8 8%10 := by omega
  have q96 : l 9 6=(a 9 7+l 9 7)/10 :=
    r.low 9 (by decide) 6 (by decide) (by decide)
  have hrlow : (a 9 7+l 9 7)/10=0 := by omega
  have o97 : a 10 7=(a 9 7+l 9 7)%10+(a 9 7+h 9 6)%10 :=
    r.odd 9 (by decide) (by decide) 7 (by decide) (by decide)
  have ha : a 10 7=(a 9 7+l 9 7)%10+(a 9 7+1)%10 := by omega
  have hs : l 10 6=(a 10 7+l 10 7)/10 :=
    r.low 10 (by decide) 6 (by decide) (by decide)
  have e106 : a 11 6=(a 10 6+l 10 6)%10+(a 10 7+h 10 6)%10 :=
    r.even 10 (by decide) (by decide) 6 (by decide) (by decide)
  have hnext : a 11 6=(2+l 10 6)%10+a 10 7%10 := by omega
  unfold FourBranches
  exact Query22RowsSevenTenScalar.seam_four_branches
    (a 7 8) (l 7 8) (a 8 8) (l 8 8) (a 9 7) (l 9 7)
    (a 10 7) (l 10 7) (l 10 6) (a 11 6) (l 14 4)
    (r.bounds 7 (by decide) 8).2.1
    (r.bounds 8 (by decide) 8).2.1
    (r.bounds 9 (by decide) 7).2.1
    (r.bounds 10 (by decide) 7).2.1
    (r.bounds 14 (by decide) 4).2.1
    hcu hb hvlow hx hrlow ha hs hnext seam

/-- The old zero-zero ninth-boundary alternative is incompatible with the
actual downstream seam. The complete NinthRules argument is retained here:
the invoked boundary theorem needs low8, not only the old24 base laws. -/
theorem no_zero_zero_boundary
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l) :
    ¬ (l 6 7=0 ∧ l 6 8=0) := by
  intro hz
  rcases hz with ⟨hw0,hv0⟩
  have four := actual_four_branches a l h r hv hl
  have boundary :=
    Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile a l h r hv hl
  unfold Query22NinthDepthBoundaryProfile.NinthBoundaryProfile at boundary
  rcases boundary with ⟨_,_,hcases⟩
  rcases hcases with h00 | h01 | h10 | h11
  · rcases h00 with ⟨_,_,profile⟩
    have hc9 : a 7 8=9 := profile.2.2.2.1
    unfold FourBranches at four
    rcases four with hcase | hcase | hcase | hcase
    all_goals
      have hc := hcase.1
      omega
  · rcases h01 with ⟨_,hv1,_⟩
    omega
  · rcases h10 with ⟨hw1,_,_⟩
    omega
  · rcases h11 with ⟨hw1,_,_⟩
    omega

#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenSeam.actual_four_branches
#print axioms UniformSixRelaxationProbe.Query22RowsSevenTenSeam.no_zero_zero_boundary
end UniformSixRelaxationProbe.Query22RowsSevenTenSeam
