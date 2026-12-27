import P196.UniformSixRelaxationProbe.Query22C0MiddlePairContinuation
import P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity
import P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile

/-! Refine the existing ThreeProfile against the valid shifted12 ninth boundary.
The bit b is the actual L(18,7), not a selected witness. Only the same Tenth
arrays and their existing shifted Left/RowFour profiles are used. The observed
adapter preserves all six input correlations and strengthens only (3,0)/(7,1).
No extra depth-eleven Boundary or full shifted24 observation is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0ThreeNinthRefinement
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
open Query22C0MiddlePairContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem small_high (a u h : Nat) (ha : a≤8) (hu : u≤1)
    (eqn : h=(a+u)/10) : h=0 := by
  omega

private theorem fourteen_high (u h : Nat) (hu : u≤1)
    (eqn : h=(14+u)/10) : h=1 := by
  omega

private theorem fourteen_remainder (g : Nat) (hg : g≤1) :
    (14+g)%10=4+g := by
  omega

private theorem even_thirteen_lower (u v h x : Nat) (hu : u≤1)
    (eqn : x=(13+u)%10+(v+h)%10) : 3≤x := by
  have first : (13+u)%10=3+u := by omega
  omega

private theorem zero_odd (x l y : Nat)
    (low : 0=(x+l)/10) (step : y=(x+l)%10+x%10) :
    x+l≤9 ∧ y=2*x+l := by
  have band : x+l≤9 := by omega
  have sum_small : x+l<10 := by omega
  have x_small : x<10 := by omega
  rw [Nat.mod_eq_of_lt sum_small,Nat.mod_eq_of_lt x_small] at step
  exact ⟨band,by omega⟩

private theorem row_fifteen (b p e : Nat) (he : e≤1)
    (low : 0=(p+e)/10)
    (step : 12+4*b=(p+e)%10+p%10) :
    p=6+2*b ∧ e=0 := by
  have band : p+e≤9 := by omega
  have sum_small : p+e<10 := by omega
  have p_small : p<10 := by omega
  rw [Nat.mod_eq_of_lt sum_small,Nat.mod_eq_of_lt p_small] at step
  omega

private theorem middle_refinement (b x l y t g p : Nat)
    (hb : b≤1) (lower : 3≤x) (hl : l≤1) (ht : t≤1) (hg : g≤1)
    (band : x+l≤9) (odd : y=2*x+l) (pvalue : p=6+2*b)
    (even : p=4+g+(y+1)%10) (low : g=(y+t)/10) :
    g=1 ∧ x=5+b ∧ l=0 ∧ y=10+2*b := by
  have ylower : 6≤y := by omega
  have yupper : y≤18 := by omega
  have gone : g=1 := by
    by_cases zero : g=0
    · have low_zero : 0=(y+t)/10 := by simpa only [zero] using low
      have small : y+t≤9 := by omega
      by_cases nine : y=9
      · rw [zero,nine] at even
        omega
      · have short : y+1<10 := by omega
        rw [zero,Nat.mod_eq_of_lt short] at even
        omega
    · omega
  have low_one : 1=(y+t)/10 := by simpa only [gone] using low
  have at_least_ten : 10≤y+t := by omega
  have not_nine : y≠9 := by
    intro nine
    rw [gone,nine] at even
    omega
  have large : 10≤y := by omega
  have remainder : (y+1)%10+9=y := by omega
  have yvalue : y=10+2*b := by omega
  have xvalue : x=5+b := by omega
  have lzero : l=0 := by omega
  exact ⟨gone,xvalue,lzero,yvalue⟩

/-- Six necessary ports, with the actual still-free bit L(18,7). -/
def ThreeNinthPorts (A L : Nat → Nat → Nat) : Prop :=
  L 14 9=1 ∧ A 13 10=5+L 18 7 ∧ L 13 10=0 ∧
  A 14 10=10+2*L 18 7 ∧ A 15 9=6+2*L 18 7 ∧ L 15 9=0

/-- Retain the entire original ThreeProfile together with the new ports. -/
def RefinedThreeProfile (A L : Nat → Nat → Nat) : Prop :=
  ThreeProfile A L ∧ ThreeNinthPorts A L

/-- The shifted left supplier contributes L(15,8)=0; RowFour contributes
A(16,9)=12+4*L(18,7). No additional depth-eleven law is used. -/
theorem three_ninth_refinement_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (p : ThreeProfile A L)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (boundary : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)) :
    RefinedThreeProfile A L := by
  have original := p
  rcases p with ⟨_a1110,_l1110,a1210,_l129,a139,l139,a149,a158⟩
  rcases left with
    ⟨_a126,_l126,_h126,_a127,_h127,_a128,_h128,
      _a136,_l136,_h136,_a137,_l137,_h137,_a138,_l138,
      _l145,_a146,_l146,_h146,_a147,_l147,_h147,_a148,_l148,_h148,
      _left_a158,l158⟩
  have even1210 : A 13 10=(A 12 10+L 12 10)%10+(A 12 11+H 12 10)%10 :=
    r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have lower : 3≤A 13 10 :=
    even_thirteen_lower (L 12 10) (A 12 11) (H 12 10) (A 13 10)
      (r.bounds 12 (by decide) 10).2.1
      (by simpa only [a1210] using even1210)
  have high139 : H 13 9=(A 13 9+H 13 8)/10 :=
    r.high 13 (by decide) 9 (by decide) (by decide)
  have h139 : H 13 9=0 :=
    small_high 7 (H 13 8) (H 13 9) (by decide)
      (r.bounds 13 (by decide) 8).2.2
      (by simpa only [a139] using high139)
  have low139 : L 13 9=(A 13 10+L 13 10)/10 :=
    r.low 13 (by decide) 9 (by decide) (by decide)
  have odd1310 : A 14 10=(A 13 10+L 13 10)%10+(A 13 10+H 13 9)%10 :=
    r.odd 13 (by decide) (by decide) 10 (by decide) (by decide)
  have local_middle := zero_odd (A 13 10) (L 13 10) (A 14 10)
    (by simpa only [l139] using low139)
    (by simpa only [h139,Nat.add_zero] using odd1310)
  have high149 : H 14 9=(A 14 9+H 14 8)/10 :=
    r.high 14 (by decide) 9 (by decide) (by decide)
  have h149 : H 14 9=1 :=
    fourteen_high (H 14 8) (H 14 9) (r.bounds 14 (by decide) 8).2.2
      (by simpa only [a149] using high149)
  have high158 : H 15 8=(A 15 8+H 15 7)/10 :=
    r.high 15 (by decide) 8 (by decide) (by decide)
  have h158 : H 15 8=0 :=
    small_high 4 (H 15 7) (H 15 8) (by decide)
      (r.bounds 15 (by decide) 7).2.2
      (by simpa only [a158] using high158)
  have low158 : L 15 8=(A 15 9+L 15 9)/10 :=
    r.low 15 (by decide) 8 (by decide) (by decide)
  have odd159 : A 16 9=(A 15 9+L 15 9)%10+(A 15 9+H 15 8)%10 :=
    r.odd 15 (by decide) (by decide) 9 (by decide) (by decide)
  have row4 : A 16 9=12+4*L 18 7 := boundary.1
  have later := row_fifteen (L 18 7) (A 15 9) (L 15 9)
    (r.bounds 15 (by decide) 9).2.1
    (by simpa only [l158] using low158)
    (by simpa only [row4,h158,Nat.add_zero] using odd159)
  have even149 : A 15 9=(A 14 9+L 14 9)%10+(A 14 10+H 14 9)%10 :=
    r.even 14 (by decide) (by decide) 9 (by decide) (by decide)
  have first := fourteen_remainder (L 14 9) (r.bounds 14 (by decide) 9).2.1
  have even_value : A 15 9=4+L 14 9+(A 14 10+1)%10 := by
    simpa only [a149,h149,first] using even149
  have low149 : L 14 9=(A 14 10+L 14 10)/10 :=
    r.low 14 (by decide) 9 (by decide) (by decide)
  have refined := middle_refinement
    (L 18 7) (A 13 10) (L 13 10) (A 14 10) (L 14 10) (L 14 9) (A 15 9)
    (r.bounds 18 (by decide) 7).2.1 lower
    (r.bounds 13 (by decide) 10).2.1 (r.bounds 14 (by decide) 10).2.1
    (r.bounds 14 (by decide) 9).2.1
    local_middle.1 local_middle.2 later.1 even_value low149
  exact ⟨original,refined.1,refined.2.1,refined.2.2.1,
    refined.2.2.2,later.1,later.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0ThreeNinthRefinement.three_ninth_refinement_core
end UniformSixRelaxationProbe.Query22C0ThreeNinthRefinement
