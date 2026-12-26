import P196.UniformSixRelaxationProbe.Query22NinthOverlapSeamRigidity

/-! Necessary ninth-depth tail cases on the SAME arrays as the overlap seam.
The core assumes only the Ninth rules and the reviewed overlap profile.
The adapter obtains that profile from an actual old24 observed window
shifted by twelve rows. No hidden-lap equality or selected model is used.
Only low laws through depth8 occur below. The zero-output arms do not fix
the next low bit; no converse, existence, or independence claim is made. -/
namespace UniformSixRelaxationProbe.Query22NinthOverlapTailProfile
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

private theorem low_quotient_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  omega

private theorem even_sixteen_unit (b t : Nat)
    (hb : b≤1) (step : 7=(16+b)%10+t) : 1=b+t := by
  omega

private theorem even_fourteen_unit (b t : Nat)
    (hb : b≤1) (step : 5=(14+b)%10+t) : 1=b+t := by
  omega

private theorem even_tail_cases (b z e : Nat)
    (hb : b≤1) (hz : z≤18) (he : e≤1)
    (low : b=(z+e)/10) (step : 1=b+(z+1)%10) :
    (b=0 ∧ z=0) ∨ (b=1 ∧ z=9 ∧ e=1) := by
  obtain ⟨lo,hi⟩ := low_quotient_band (z+e) b low
  clear low
  rcases (show b=0 ∨ b=1 by omega) with zero | one
  · left
    constructor
    · exact zero
    · omega
  · right
    constructor
    · exact one
    · omega

private theorem odd_one_zero (x e : Nat)
    (he : e≤1) (low : 1=(x+e)/10)
    (step : 0=(x+e)%10+x%10) : x=10 ∧ e=0 := by
  obtain ⟨lo,hi⟩ := low_quotient_band (x+e) 1 low
  clear low
  omega

private theorem odd_one_nine (x e : Nat)
    (he : e≤1) (low : 1=(x+e)/10)
    (step : 9=(x+e)%10+x%10) :
    (x=9 ∧ e=1) ∨ (x=14 ∧ e=1) := by
  obtain ⟨lo,hi⟩ := low_quotient_band (x+e) 1 low
  clear low
  by_cases nine : x=9
  · left
    exact ⟨nine, by omega⟩
  · right
    have lower : 10≤x := by omega
    omega

private theorem odd_zero_zero (x e : Nat)
    (low : 0=(x+e)/10) (step : 0=(x+e)%10+x%10) :
    x=0 ∧ e=0 := by
  obtain ⟨lo,hi⟩ := low_quotient_band (x+e) 0 low
  clear low
  omega

private theorem odd_zero_nine (x e : Nat)
    (he : e≤1) (low : 0=(x+e)/10)
    (step : 9=(x+e)%10+x%10) : x=4 ∧ e=1 := by
  obtain ⟨lo,hi⟩ := low_quotient_band (x+e) 0 low
  clear low
  omega

def RowSevenNinthCases (a l : Nat → Nat → Nat) : Prop :=
  (a 7 9=10 ∧ l 7 9=0 ∧ a 8 9=0 ∧ l 8 8=0) ∨
  (a 7 9=9 ∧ l 7 9=1 ∧ a 8 9=9 ∧ l 8 8=1 ∧ l 8 9=1) ∨
  (a 7 9=14 ∧ l 7 9=1 ∧ a 8 9=9 ∧ l 8 8=1 ∧ l 8 9=1)

def RowNineNinthCases (a l : Nat → Nat → Nat) : Prop :=
  (a 9 9=0 ∧ l 9 9=0 ∧ a 10 9=0 ∧ l 10 8=0) ∨
  (a 9 9=4 ∧ l 9 9=1 ∧ a 10 9=9 ∧ l 10 8=1 ∧ l 10 9=1)

def OverlapTailProfile (a l : Nat → Nat → Nat) : Prop :=
  RowSevenNinthCases a l ∧ RowNineNinthCases a l

/-- The overlap profile alone supplies all coefficient and inlet anchors.
Every additional law is taken from the same Ninth-rule arrays. -/
theorem ninth_overlap_tail_profile_core
    (a l h : Nat → Nat → Nat)
    (r : Query22NinthDepthRules.Rules a l h)
    (p : Query22NinthOverlapSeamRigidity.OverlapSeamProfile a l) :
    OverlapTailProfile a l := by
  rcases p with ⟨tuple,_,_,_,_,tail⟩
  rcases tuple with ⟨a78,l78,_,_,_⟩
  rcases tail with ⟨a88,a98,l98,_,_,a108,a118,_,_,_⟩
  have hh78 : h 7 8=(a 7 8+h 7 7)/10 :=
    r.high 7 (by decide) 8 (by decide) (by decide)
  have h78 : h 7 8=0 :=
    high_small 7 (h 7 7) (h 7 8) (by decide)
      (r.bounds 7 (by decide) 7).2.2
      (by simpa only [a78] using hh78)
  have hh88 : h 8 8=(a 8 8+h 8 7)/10 :=
    r.high 8 (by decide) 8 (by decide) (by decide)
  have h88 : h 8 8=1 :=
    high_middle 16 (h 8 7) (h 8 8) (by decide) (by decide)
      (r.bounds 8 (by decide) 7).2.2
      (by simpa only [a88] using hh88)
  have hh98 : h 9 8=(a 9 8+h 9 7)/10 :=
    r.high 9 (by decide) 8 (by decide) (by decide)
  have h98 : h 9 8=0 :=
    high_small 7 (h 9 7) (h 9 8) (by decide)
      (r.bounds 9 (by decide) 7).2.2
      (by simpa only [a98] using hh98)
  have hh108 : h 10 8=(a 10 8+h 10 7)/10 :=
    r.high 10 (by decide) 8 (by decide) (by decide)
  have h108 : h 10 8=1 :=
    high_middle 14 (h 10 7) (h 10 8) (by decide) (by decide)
      (r.bounds 10 (by decide) 7).2.2
      (by simpa only [a108] using hh108)
  have low88 : l 8 8=(a 8 9+l 8 9)/10 :=
    r.low 8 (by decide) 8 (by decide) (by decide)
  have even88 : a 9 8=(a 8 8+l 8 8)%10+(a 8 9+h 8 8)%10 :=
    r.even 8 (by decide) (by decide) 8 (by decide) (by decide)
  have unit88 : 1=l 8 8+(a 8 9+1)%10 :=
    even_sixteen_unit (l 8 8) ((a 8 9+1)%10)
      (r.bounds 8 (by decide) 8).2.1
      (by simpa only [a98,a88,h88] using even88)
  have pair8 :
      (l 8 8=0 ∧ a 8 9=0) ∨
      (l 8 8=1 ∧ a 8 9=9 ∧ l 8 9=1) :=
    even_tail_cases (l 8 8) (a 8 9) (l 8 9)
      (r.bounds 8 (by decide) 8).2.1
      (r.bounds 8 (by decide) 9).1
      (r.bounds 8 (by decide) 9).2.1 low88 unit88
  have low108 : l 10 8=(a 10 9+l 10 9)/10 :=
    r.low 10 (by decide) 8 (by decide) (by decide)
  have even108 : a 11 8=(a 10 8+l 10 8)%10+(a 10 9+h 10 8)%10 :=
    r.even 10 (by decide) (by decide) 8 (by decide) (by decide)
  have unit108 : 1=l 10 8+(a 10 9+1)%10 :=
    even_fourteen_unit (l 10 8) ((a 10 9+1)%10)
      (r.bounds 10 (by decide) 8).2.1
      (by simpa only [a118,a108,h108] using even108)
  have pair10 :
      (l 10 8=0 ∧ a 10 9=0) ∨
      (l 10 8=1 ∧ a 10 9=9 ∧ l 10 9=1) :=
    even_tail_cases (l 10 8) (a 10 9) (l 10 9)
      (r.bounds 10 (by decide) 8).2.1
      (r.bounds 10 (by decide) 9).1
      (r.bounds 10 (by decide) 9).2.1 low108 unit108
  have low78 : l 7 8=(a 7 9+l 7 9)/10 :=
    r.low 7 (by decide) 8 (by decide) (by decide)
  have odd79 : a 8 9=(a 7 9+l 7 9)%10+(a 7 9+h 7 8)%10 :=
    r.odd 7 (by decide) (by decide) 9 (by decide) (by decide)
  have sevenCases : RowSevenNinthCases a l := by
    unfold RowSevenNinthCases
    rcases pair8 with zero | nine
    · rcases zero with ⟨l88,a89⟩
      obtain ⟨a79,l79⟩ :=
        odd_one_zero (a 7 9) (l 7 9)
          (r.bounds 7 (by decide) 9).2.1
          (by simpa only [l78] using low78)
          (by simpa only [a89,h78,Nat.add_zero] using odd79)
      exact Or.inl ⟨a79,l79,a89,l88⟩
    · rcases nine with ⟨l88,a89,l89⟩
      have choices :=
        odd_one_nine (a 7 9) (l 7 9)
          (r.bounds 7 (by decide) 9).2.1
          (by simpa only [l78] using low78)
          (by simpa only [a89,h78,Nat.add_zero] using odd79)
      rcases choices with ⟨a79,l79⟩ | ⟨a79,l79⟩
      · exact Or.inr (Or.inl ⟨a79,l79,a89,l88,l89⟩)
      · exact Or.inr (Or.inr ⟨a79,l79,a89,l88,l89⟩)
  have low98 : l 9 8=(a 9 9+l 9 9)/10 :=
    r.low 9 (by decide) 8 (by decide) (by decide)
  have odd99 : a 10 9=(a 9 9+l 9 9)%10+(a 9 9+h 9 8)%10 :=
    r.odd 9 (by decide) (by decide) 9 (by decide) (by decide)
  have nineCases : RowNineNinthCases a l := by
    unfold RowNineNinthCases
    rcases pair10 with zero | nine
    · rcases zero with ⟨l108,a109⟩
      obtain ⟨a99,l99⟩ :=
        odd_zero_zero (a 9 9) (l 9 9)
          (by simpa only [l98] using low98)
          (by simpa only [a109,h98,Nat.add_zero] using odd99)
      exact Or.inl ⟨a99,l99,a109,l108⟩
    · rcases nine with ⟨l108,a109,l109⟩
      obtain ⟨a99,l99⟩ :=
        odd_zero_nine (a 9 9) (l 9 9)
          (r.bounds 9 (by decide) 9).2.1
          (by simpa only [l98] using low98)
          (by simpa only [a109,h98,Nat.add_zero] using odd99)
      exact Or.inr ⟨a99,l99,a109,l108,l109⟩
  exact ⟨sevenCases,nineCases⟩

/-- An actual observed shifted window supplies the overlap profile.
All three arrays are shared with the current Ninth-rule window. -/
theorem ninth_overlap_tail_profile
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
    OverlapTailProfile a l := by
  exact ninth_overlap_tail_profile_core a l h r
    (Query22NinthOverlapSeamRigidity.ninth_overlap_seam_rigidity
      a l h r hv hl later laterValues laterInlets)

#print axioms UniformSixRelaxationProbe.Query22NinthOverlapTailProfile.ninth_overlap_tail_profile_core
#print axioms UniformSixRelaxationProbe.Query22NinthOverlapTailProfile.ninth_overlap_tail_profile
end UniformSixRelaxationProbe.Query22NinthOverlapTailProfile
