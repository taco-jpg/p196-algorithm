import P196.UniformSixRelaxationProbe.Query22NinthDepthSeamIntersection
import P196.UniformSixRelaxationProbe.Query22SeamSixthRigidity
import P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity

/-! Necessary rigidity at an overlap of two observed windows on the SAME arrays.
The core keeps the three additional overlap anchors explicit. The adapter
uses a genuine old24 observed window shifted by twelve rows; it does not
identify hidden rows across a temporal period. No unmentioned carry is fixed.
All new arithmetic proofs below are scalar Nat lemmas. -/
namespace UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem high_small (n p q : Nat)
    (hn : n≤8) (hp : p≤1) (eq : q=(n+p)/10) : q=0 := by
  omega

private theorem high_middle (n p q : Nat)
    (hn0 : 10≤n) (hn1 : n≤18) (hp : p≤1)
    (eq : q=(n+p)/10) : q=1 := by
  omega

private theorem seam_seventh (x e : Nat) (he : e≤1)
    (low : 0=(x+e)/10)
    (step : 18=(x+e)%10+x%10) : x=9 ∧ e=0 := by
  omega

private theorem even_eleven_upper (x b z : Nat) (hb : b≤1)
    (step : x=(11+b)%10+(z+1)%10) : x≤11 := by
  omega

private theorem even_sixteen_lower (x b z : Nat) (hb : b≤1)
    (step : x=(16+b)%10+(z+1)%10) : 6≤x := by
  omega

private theorem even_four_seam (u y e : Nat)
    (hu : u≤1) (he : e≤1) (_hy : y≤18)
    (low : u=(y+e)/10)
    (step : 9=(4+u)%10+y%10) : y=5+9*u := by
  rcases (show u=0 ∨ u=1 by omega) with hz | ho
  · rw [hz] at low step ⊢
    omega
  · rw [ho] at low step ⊢
    omega

private theorem even_thirteen_seam (u y e : Nat)
    (hu : u≤1) (he : e≤1) (_hy : y≤18)
    (low : u=(y+e)/10)
    (step : 9=(13+u)%10+(y+1)%10) : y=5+9*u := by
  rcases (show u=0 ∨ u=1 by omega) with hz | ho
  · rw [hz] at low step ⊢
    omega
  · rw [ho] at low step ⊢
    omega

private theorem odd_one_lower (x e u : Nat)
    (_hx : x≤18) (he : e≤1) (_hu : u≤1)
    (low : 1=(x+e)/10)
    (step : 5+9*u=(x+e)%10+x%10) : 12≤x := by
  have hband : 10≤x+e ∧ x+e≤19 := by omega
  by_cases hsmall : x<10
  · have hx9 : x=9 := by omega
    have he1 : e=1 := by omega
    rw [hx9, he1] at step
    change 5+9*u=9 at step
    omega
  · have hx10 : 10≤x := by omega
    have hquot : x/10=1 := by omega
    have hfirst : (x+e)%10+10=x+e := by omega
    have hsecond : x%10+10=x := by omega
    omega

private theorem odd_zero_forced (x e u : Nat)
    (he : e≤1) (_hu : u≤1) (hx : 6≤x)
    (low : 0=(x+e)/10)
    (step : 5+9*u=(x+e)%10+x%10) :
    u=1 ∧ x=7 ∧ e=0 := by
  omega

private theorem even_fourteen_lower (x b z : Nat) (hb : b≤1)
    (step : x=(14+b)%10+(z+1)%10) : 4≤x := by
  omega

private theorem seam_eighth (x e g : Nat)
    (he : e≤1) (_hg : g≤1) (hx : 4≤x)
    (low : 0=(x+e)/10)
    (step : 1+9*g=(x+e)%10+x%10) :
    g=1 ∧ x=5 ∧ e=0 := by
  omega

private theorem incompatible_bounds (x : Nat)
    (lo : 12≤x) (hi : x≤11) : False := by
  omega

private theorem incompatible_bits (x : Nat)
    (zero : x=0) (one : x=1) : False := by
  omega

def SeamTuple (a l : Nat → Nat → Nat) : Prop :=
  a 7 8=7 ∧ l 7 8=1 ∧ a 9 7=6 ∧ l 9 7=0 ∧ l 14 4=0

def EighthSeamProfile (a l : Nat → Nat → Nat) : Prop :=
  a 8 8=16 ∧ a 9 8=7 ∧ l 9 8=0 ∧
  a 10 7=13 ∧ l 10 7=1 ∧ a 10 8=14 ∧
  a 11 8=5 ∧ l 11 8=0 ∧ l 12 7=1 ∧ a 12 8=10

def OverlapSeamProfile (a l : Nat → Nat → Nat) : Prop :=
  SeamTuple a l ∧ a 11 6=6 ∧ l 11 6=0 ∧
  a 11 7=9 ∧ l 11 7=0 ∧ EighthSeamProfile a l

private theorem five_branch_excluded
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (h77 : h 7 7=1) (h87 : h 8 7=0) (h96 : h 9 6=1)
    (a117 : a 11 7=9)
    (hc : a 7 8=5) (hu : l 7 8=0)
    (hx : a 9 7=1) (hr : l 9 7=1) : False := by
  have o78 : a 8 8=(a 7 8+l 7 8)%10+(a 7 8+h 7 7)%10 :=
    r.odd 7 (by decide) (by decide) 8 (by decide) (by decide)
  have a88 : a 8 8=11 := by
    simpa only [hc,hu,h77] using o78
  have hh88 : h 8 8=(a 8 8+h 8 7)/10 :=
    r.high 8 (by decide) 8 (by decide) (by decide)
  have h88 : h 8 8=1 := by
    simpa only [a88,h87] using hh88
  have e88 : a 9 8=(a 8 8+l 8 8)%10+(a 8 9+h 8 8)%10 :=
    r.even 8 (by decide) (by decide) 8 (by decide) (by decide)
  have upper : a 9 8≤11 :=
    even_eleven_upper (a 9 8) (l 8 8) (a 8 9)
      (r.bounds 8 (by decide) 8).2.1
      (by simpa only [a88,h88] using e88)
  have o97 : a 10 7=(a 9 7+l 9 7)%10+(a 9 7+h 9 6)%10 :=
    r.odd 9 (by decide) (by decide) 7 (by decide) (by decide)
  have a107 : a 10 7=4 := by
    simpa only [hx,hr,h96] using o97
  have hh107 : h 10 7=(a 10 7+h 10 6)/10 :=
    r.high 10 (by decide) 7 (by decide) (by decide)
  have h107 : h 10 7=0 :=
    high_small 4 (h 10 6) (h 10 7) (by decide)
      (r.bounds 10 (by decide) 6).2.2
      (by simpa only [a107] using hh107)
  have e107 : a 11 7=(a 10 7+l 10 7)%10+(a 10 8+h 10 7)%10 :=
    r.even 10 (by decide) (by decide) 7 (by decide) (by decide)
  have low107 : l 10 7=(a 10 8+l 10 8)/10 :=
    r.low 10 (by decide) 7 (by decide) (by decide)
  have a108 : a 10 8=5+9*l 10 7 :=
    even_four_seam (l 10 7) (a 10 8) (l 10 8)
      (r.bounds 10 (by decide) 7).2.1
      (r.bounds 10 (by decide) 8).2.1
      (r.bounds 10 (by decide) 8).1 low107
      (by simpa only [a117,a107,h107,Nat.add_zero] using e107)
  have hh97 : h 9 7=(a 9 7+h 9 6)/10 :=
    r.high 9 (by decide) 7 (by decide) (by decide)
  have h97 : h 9 7=0 := by
    simpa only [hx,h96] using hh97
  have low97 : l 9 7=(a 9 8+l 9 8)/10 :=
    r.low 9 (by decide) 7 (by decide) (by decide)
  have o98 : a 10 8=(a 9 8+l 9 8)%10+(a 9 8+h 9 7)%10 :=
    r.odd 9 (by decide) (by decide) 8 (by decide) (by decide)
  have lower : 12≤a 9 8 :=
    odd_one_lower (a 9 8) (l 9 8) (l 10 7)
      (r.bounds 9 (by decide) 8).1
      (r.bounds 9 (by decide) 8).2.1
      (r.bounds 10 (by decide) 7).2.1
      (by simpa only [hr] using low97)
      (by simpa only [a108,h97,Nat.add_zero] using o98)
  exact incompatible_bounds (a 9 8) lower upper

private theorem seven_branch_profile
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (h77 : h 7 7=1) (h87 : h 8 7=0) (h96 : h 9 6=1)
    (a117 : a 11 7=9) (l117 : l 11 7=0) (h117 : h 11 7=0)
    (anchor : a 12 8=1+9*l 12 7)
    (hc : a 7 8=7) (hu : l 7 8=1)
    (hx : a 9 7=6) (hr : l 9 7=0) :
    EighthSeamProfile a l := by
  have o78 : a 8 8=(a 7 8+l 7 8)%10+(a 7 8+h 7 7)%10 :=
    r.odd 7 (by decide) (by decide) 8 (by decide) (by decide)
  have a88 : a 8 8=16 := by
    simpa only [hc,hu,h77] using o78
  have hh88 : h 8 8=(a 8 8+h 8 7)/10 :=
    r.high 8 (by decide) 8 (by decide) (by decide)
  have h88 : h 8 8=1 := by
    simpa only [a88,h87] using hh88
  have e88 : a 9 8=(a 8 8+l 8 8)%10+(a 8 9+h 8 8)%10 :=
    r.even 8 (by decide) (by decide) 8 (by decide) (by decide)
  have lower98 : 6≤a 9 8 :=
    even_sixteen_lower (a 9 8) (l 8 8) (a 8 9)
      (r.bounds 8 (by decide) 8).2.1
      (by simpa only [a88,h88] using e88)
  have o97 : a 10 7=(a 9 7+l 9 7)%10+(a 9 7+h 9 6)%10 :=
    r.odd 9 (by decide) (by decide) 7 (by decide) (by decide)
  have a107 : a 10 7=13 := by
    simpa only [hx,hr,h96] using o97
  have hh107 : h 10 7=(a 10 7+h 10 6)/10 :=
    r.high 10 (by decide) 7 (by decide) (by decide)
  have h107 : h 10 7=1 :=
    high_middle 13 (h 10 6) (h 10 7) (by decide) (by decide)
      (r.bounds 10 (by decide) 6).2.2
      (by simpa only [a107] using hh107)
  have e107 : a 11 7=(a 10 7+l 10 7)%10+(a 10 8+h 10 7)%10 :=
    r.even 10 (by decide) (by decide) 7 (by decide) (by decide)
  have low107 : l 10 7=(a 10 8+l 10 8)/10 :=
    r.low 10 (by decide) 7 (by decide) (by decide)
  have a108linear : a 10 8=5+9*l 10 7 :=
    even_thirteen_seam (l 10 7) (a 10 8) (l 10 8)
      (r.bounds 10 (by decide) 7).2.1
      (r.bounds 10 (by decide) 8).2.1
      (r.bounds 10 (by decide) 8).1 low107
      (by simpa only [a117,a107,h107] using e107)
  have hh97 : h 9 7=(a 9 7+h 9 6)/10 :=
    r.high 9 (by decide) 7 (by decide) (by decide)
  have h97 : h 9 7=0 := by
    simpa only [hx,h96] using hh97
  have low97 : l 9 7=(a 9 8+l 9 8)/10 :=
    r.low 9 (by decide) 7 (by decide) (by decide)
  have o98 : a 10 8=(a 9 8+l 9 8)%10+(a 9 8+h 9 7)%10 :=
    r.odd 9 (by decide) (by decide) 8 (by decide) (by decide)
  obtain ⟨l107,a98,l98⟩ :=
    odd_zero_forced (a 9 8) (l 9 8) (l 10 7)
      (r.bounds 9 (by decide) 8).2.1
      (r.bounds 10 (by decide) 7).2.1 lower98
      (by simpa only [hr] using low97)
      (by simpa only [a108linear,h97,Nat.add_zero] using o98)
  have a108 : a 10 8=14 := by
    simpa only [l107] using a108linear
  have hh108 : h 10 8=(a 10 8+h 10 7)/10 :=
    r.high 10 (by decide) 8 (by decide) (by decide)
  have h108 : h 10 8=1 := by
    simpa only [a108,h107] using hh108
  have e108 : a 11 8=(a 10 8+l 10 8)%10+(a 10 9+h 10 8)%10 :=
    r.even 10 (by decide) (by decide) 8 (by decide) (by decide)
  have lower118 : 4≤a 11 8 :=
    even_fourteen_lower (a 11 8) (l 10 8) (a 10 9)
      (r.bounds 10 (by decide) 8).2.1
      (by simpa only [a108,h108] using e108)
  have low117 : l 11 7=(a 11 8+l 11 8)/10 :=
    r.low 11 (by decide) 7 (by decide) (by decide)
  have o118 : a 12 8=(a 11 8+l 11 8)%10+(a 11 8+h 11 7)%10 :=
    r.odd 11 (by decide) (by decide) 8 (by decide) (by decide)
  obtain ⟨l127,a118,l118⟩ :=
    seam_eighth (a 11 8) (l 11 8) (l 12 7)
      (r.bounds 11 (by decide) 8).2.1
      (r.bounds 12 (by decide) 7).2.1 lower118
      (by simpa only [l117] using low117)
      (by simpa only [anchor,h117,Nat.add_zero] using o118)
  have a128 : a 12 8=10 := by
    simpa only [l127] using anchor
  exact ⟨a88,a98,l98,a107,l107,a108,a118,l118,l127,a128⟩

/-- Exactly three additional overlap anchors; all laws and observations use
the same arrays. No second-window or hidden-period hypothesis is implicit. -/
theorem ninth_overlap_seam_rigidity_core
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l)
    (pzero : l 14 4=0)
    (anchor7 : a 12 7=18)
    (anchor8 : a 12 8=1+9*l 12 7) :
    OverlapSeamProfile a l := by
  obtain ⟨_,cs,_,a115⟩ :=
    Query22SixthDepthRigidity.sixth_depth_rigidity a l h r.base hv hl
  rcases cs with ⟨_,_,a76,a86,a96,_,_,_⟩
  obtain ⟨sc,_,_⟩ :=
    Query22SeventhEighthProfile.seventh_eighth_profile a l h r.base hv hl
  rcases sc with ⟨_,_,_,a77,a87⟩
  have hh76 : h 7 6=(a 7 6+h 7 5)/10 :=
    r.high 7 (by decide) 6 (by decide) (by decide)
  have h76 : h 7 6=1 :=
    high_middle 10 (h 7 5) (h 7 6) (by decide) (by decide)
      (r.bounds 7 (by decide) 5).2.2
      (by simpa only [a76] using hh76)
  have hh77 : h 7 7=(a 7 7+h 7 6)/10 :=
    r.high 7 (by decide) 7 (by decide) (by decide)
  have h77 : h 7 7=1 := by
    simpa only [a77,h76] using hh77
  have hh86 : h 8 6=(a 8 6+h 8 5)/10 :=
    r.high 8 (by decide) 6 (by decide) (by decide)
  have h86 : h 8 6=0 :=
    high_small 1 (h 8 5) (h 8 6) (by decide)
      (r.bounds 8 (by decide) 5).2.2
      (by simpa only [a86] using hh86)
  have hh87 : h 8 7=(a 8 7+h 8 6)/10 :=
    r.high 8 (by decide) 7 (by decide) (by decide)
  have h87 : h 8 7=0 := by
    simpa only [a87,h86] using hh87
  have hh96 : h 9 6=(a 9 6+h 9 5)/10 :=
    r.high 9 (by decide) 6 (by decide) (by decide)
  have h96 : h 9 6=1 :=
    high_middle 11 (h 9 5) (h 9 6) (by decide) (by decide)
      (r.bounds 9 (by decide) 5).2.2
      (by simpa only [a96] using hh96)
  have seam :=
    Query22SeamSixthRigidity.seam_sixth_profile a l h r.base hv hl
  have a116 : a 11 6=6 := by
    simpa only [pzero,Nat.mul_zero,Nat.add_zero] using seam.2.1
  have l116 : l 11 6=0 := by
    simpa only [pzero] using seam.2.2
  have hh115 : h 11 5=(a 11 5+h 11 4)/10 :=
    r.high 11 (by decide) 5 (by decide) (by decide)
  have h115 : h 11 5=0 :=
    high_small 4 (h 11 4) (h 11 5) (by decide)
      (r.bounds 11 (by decide) 4).2.2
      (by simpa only [a115] using hh115)
  have hh116 : h 11 6=(a 11 6+h 11 5)/10 :=
    r.high 11 (by decide) 6 (by decide) (by decide)
  have h116 : h 11 6=0 := by
    simpa only [a116,h115] using hh116
  have low116 : l 11 6=(a 11 7+l 11 7)/10 :=
    r.low 11 (by decide) 6 (by decide) (by decide)
  have o117 : a 12 7=(a 11 7+l 11 7)%10+(a 11 7+h 11 6)%10 :=
    r.odd 11 (by decide) (by decide) 7 (by decide) (by decide)
  obtain ⟨a117,l117⟩ :=
    seam_seventh (a 11 7) (l 11 7) (r.bounds 11 (by decide) 7).2.1
      (by simpa only [l116] using low116)
      (by simpa only [anchor7,h116,Nat.add_zero] using o117)
  have hh117 : h 11 7=(a 11 7+h 11 6)/10 :=
    r.high 11 (by decide) 7 (by decide) (by decide)
  have h117 : h 11 7=0 := by
    simpa only [a117,h116] using hh117
  have branches :=
    Query22NinthDepthSeamIntersection.seam_three_branches a l h r hv hl
  unfold Query22NinthDepthSeamIntersection.ThreeBranches at branches
  rcases branches with five | seven | eight
  · rcases five with ⟨hc,hu,hx,hr,_⟩
    exact False.elim
      (five_branch_excluded a l h r h77 h87 h96 a117 hc hu hx hr)
  · rcases seven with ⟨hc,hu,hx,hr,_⟩
    have tail :=
      seven_branch_profile a l h r h77 h87 h96
        a117 l117 h117 anchor8 hc hu hx hr
    exact ⟨⟨hc,hu,hx,hr,pzero⟩,a116,l116,a117,l117,tail⟩
  · exact False.elim (incompatible_bits (l 14 4) pzero eight.2.2.2.2)

/-- An actual observed old24 window starting at row12 supplies the three
anchors. Its hidden fields are the corresponding shifted SAME arrays. -/
theorem ninth_overlap_seam_rigidity
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (hv : Query22TwoLapFiniteModel.Values a)
    (hl : Query22TwoLapFiniteModel.Inlets l)
    (later : Query22TwoLapTwentyFourRules.Rules
      (fun i d => a (i+12) d)
      (fun i d => l (i+12) d)
      (fun i d => h (i+12) d))
    (laterValues : Query22TwoLapFiniteModel.Values (fun i d => a (i+12) d))
    (laterInlets : Query22TwoLapFiniteModel.Inlets (fun i d => l (i+12) d)) :
    OverlapSeamProfile a l := by
  have zero :=
    Query22LeftCarryZero.left_fourth_carries_zero
      (fun i d => a (i+12) d)
      (fun i d => l (i+12) d)
      (fun i d => h (i+12) d)
      later laterValues laterInlets
  have left :=
    Query22LeftBoundaryRigidity.left_boundary_profile
      (fun i d => a (i+12) d)
      (fun i d => l (i+12) d)
      (fun i d => h (i+12) d)
      later laterValues laterInlets
  have pzero : l 14 4=0 := zero.1
  have anchor7 : a 12 7=18 := left.2.2.2.1
  have anchor8 : a 12 8=1+9*l 12 7 := left.2.2.2.2.2.1
  exact ninth_overlap_seam_rigidity_core a l h r hv hl pzero anchor7 anchor8

#print axioms UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity_core
#print axioms UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity
end UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity
