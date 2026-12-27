import P196.UniformSixRelaxationProbe.Query22C0HighPairContinuation
import P196.UniformSixRelaxationProbe.Query22NinthDepthBoundaryProfile
import P196.UniformSixRelaxationProbe.Query22LeftBoundaryRigidity

/-! SAME-array Tenth-only continuation of the common Six/Eight nine-tail.
The actual bit is L(18,7). The shifted observed Ninth equation is reused;
no extra Boundary, low10 law, full shift24, period or witness is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0NineTailRefinement
open Query22ThirdObservedLapTenthRules Query22C0HighPairContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

structure NineTail (A L : Nat → Nat → Nat) : Prop where
  coefficient13 : A 13 9=9
  low13 : L 13 9=0
  coefficient14 : A 14 9=9
  low14 : L 14 9=1
  eighth15 : A 15 8=9

structure Refinement (A L H : Nat → Nat → Nat) : Prop where
  tenth13 : A 13 10=7+L 18 7
  low13 : L 13 10=0
  tenth14 : A 14 10=15+2*L 18 7
  ninth15 : A 15 9=5+2*L 18 7
  low15 : L 15 9=1
  eighth13 : A 13 8=9
  high138 : H 13 8=1
  high139 : H 13 9=1
  high149 : H 14 9=0
  high157 : H 15 7=1
  high158 : H 15 8=1

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have rem : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem decimal_remainder_one (n : Nat)
    (lower : 10≤n) (upper : n≤19) : n%10+10=n := by
  have quotient : n/10=1 := by omega
  have split := Nat.mod_add_div n 10
  rw [quotient] at split
  simpa only [Nat.mul_one] using split

private theorem nine_high_forced (h : Nat) (bit : h≤1)
    (step : 9=9+(9+h)%10) : h=1 := by
  have choices : h=0 ∨ h=1 := by
    clear step
    omega
  rcases choices with zero | one
  · have impossible : (9:Nat)=18 := by simpa only [zero] using step
    omega
  · exact one

private theorem row_fifteen_scalar (p e b : Nat)
    (bit : e≤1) (small : p+e≤9)
    (step : 12+4*b=(p+e)%10+(p+1)%10) :
    p=5+2*b ∧ e=1 := by
  have sumSmall : p+e<10 := by
    clear step
    omega
  rw [Nat.mod_eq_of_lt sumSmall] at step
  by_cases nine : p=9
  · have zero : e=0 := by
      clear step
      omega
    have impossible : 12+4*b=9 := by simpa only [nine,zero] using step
    omega
  · have nextSmall : p+1<10 := by
      clear step
      omega
    rw [Nat.mod_eq_of_lt nextSmall] at step
    constructor <;> omega

private theorem row_fourteen_scalar (n k b : Nat)
    (bound : n≤18) (bitk : k≤1) (bitb : b≤1)
    (low : 1=(n+k)/10) (step : 5+2*b=n%10) :
    n=15+2*b := by
  obtain ⟨lower,upper⟩ := decimal_band (n+k) 1 low
  clear low
  by_cases nine : n=9
  · have impossible : 5+2*b=9 := by simpa only [nine] using step
    omega
  · have large : 10≤n := by
      clear step
      omega
    have rem : n%10+10=n :=
      decimal_remainder_one n large (Nat.le_trans bound (by decide))
    omega

private theorem row_thirteen_scalar (x l b : Nat)
    (bit : l≤1) (small : x+l≤9)
    (step : 15+2*b=(x+l)%10+(x+1)%10) :
    x=7+b ∧ l=0 := by
  have sumSmall : x+l<10 := by
    clear step
    omega
  rw [Nat.mod_eq_of_lt sumSmall] at step
  by_cases nine : x=9
  · have zero : l=0 := by
      clear step
      omega
    have impossible : 15+2*b=9 := by simpa only [nine,zero] using step
    omega
  · have nextSmall : x+1<10 := by
      clear step
      omega
    rw [Nat.mod_eq_of_lt nextSmall] at step
    constructor <;> omega

/-- Only exact existing left/shifted-Ninth data is added to the same Tenth arrays. -/
theorem nine_tail_refinement_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (tail : NineTail A L)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (a168 : A 16 8=9)
    (four : Query22NinthDepthBoundaryProfile.RowFourNinth
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)) :
    Refinement A L H := by
  rcases left with
    ⟨_a126,_l126,_h126,_a127,_h127,_a128,_h128,_a136,_l136,_h136,
      _a137,_l137,h137,a138cases,_l138,_l145,_a146,_l146,_h146,
      _a147,_l147,_h147,_a148,_l148,h148,_a158cases,l158⟩
  have high137 : H 13 7=1 := h137
  have high148 : H 14 8=0 := h148
  have low158 : L 15 8=0 := l158
  have eighth13cases : A 13 8=4 ∨ A 13 8=9 := a138cases
  have seam : A 16 9=12+4*L 18 7 := four.1
  have odd139 : A 14 9=(A 13 9+L 13 9)%10+(A 13 9+H 13 8)%10 :=
    r.odd 13 (by decide) (by decide) 9 (by decide) (by decide)
  have h138 : H 13 8=1 := nine_high_forced (H 13 8)
    (r.bounds 13 (by decide) 8).2.2
    (by simpa only [tail.coefficient13,tail.low13,tail.coefficient14] using odd139)
  have high138 : H 13 8=(A 13 8+H 13 7)/10 :=
    r.high 13 (by decide) 8 (by decide) (by decide)
  have quotient138 : 1=(A 13 8+1)/10 := by
    simpa only [h138,high137] using high138
  have a138 : A 13 8=9 := by
    rcases eighth13cases with four | nine
    · have impossible : (1:Nat)=0 := by simpa only [four] using quotient138
      cases impossible
    · exact nine
  have high139 : H 13 9=(A 13 9+H 13 8)/10 :=
    r.high 13 (by decide) 9 (by decide) (by decide)
  have h139 : H 13 9=1 := by
    simpa only [tail.coefficient13,h138] using high139
  have high149 : H 14 9=(A 14 9+H 14 8)/10 :=
    r.high 14 (by decide) 9 (by decide) (by decide)
  have h149 : H 14 9=0 := by
    simpa only [tail.coefficient14,high148] using high149
  have odd158 : A 16 8=(A 15 8+L 15 8)%10+(A 15 8+H 15 7)%10 :=
    r.odd 15 (by decide) (by decide) 8 (by decide) (by decide)
  have h157 : H 15 7=1 := nine_high_forced (H 15 7)
    (r.bounds 15 (by decide) 7).2.2
    (by simpa only [a168,tail.eighth15,low158] using odd158)
  have high158 : H 15 8=(A 15 8+H 15 7)/10 :=
    r.high 15 (by decide) 8 (by decide) (by decide)
  have h158 : H 15 8=1 := by
    simpa only [tail.eighth15,h157] using high158
  have low159 : 0=(A 15 9+L 15 9)/10 := by
    simpa only [low158] using
      (r.low 15 (by decide) 8 (by decide) (by decide))
  have small159 : A 15 9+L 15 9≤9 :=
    (decimal_band (A 15 9+L 15 9) 0 low159).2
  have odd159 : 12+4*L 18 7=(A 15 9+L 15 9)%10+(A 15 9+1)%10 := by
    simpa only [seam,h158] using
      (r.odd 15 (by decide) (by decide) 9 (by decide) (by decide))
  obtain ⟨pform,eone⟩ := row_fifteen_scalar
    (A 15 9) (L 15 9) (L 18 7)
    (r.bounds 15 (by decide) 9).2.1 small159 odd159
  have low149 : 1=(A 14 10+L 14 10)/10 := by
    simpa only [tail.low14] using
      (r.low 14 (by decide) 9 (by decide) (by decide))
  have even149 : 5+2*L 18 7=(A 14 10)%10 := by
    have nineOne : (9+1 : Nat)%10=0 := by decide
    simpa only [pform,tail.coefficient14,tail.low14,h149,nineOne,Nat.add_zero,Nat.zero_add] using
      (r.even 14 (by decide) (by decide) 9 (by decide) (by decide))
  have nform : A 14 10=15+2*L 18 7 := row_fourteen_scalar
    (A 14 10) (L 14 10) (L 18 7)
    (r.bounds 14 (by decide) 10).1 (r.bounds 14 (by decide) 10).2.1
    (r.bounds 18 (by decide) 7).2.1 low149 even149
  have low139 : 0=(A 13 10+L 13 10)/10 := by
    simpa only [tail.low13] using
      (r.low 13 (by decide) 9 (by decide) (by decide))
  have small1310 : A 13 10+L 13 10≤9 :=
    (decimal_band (A 13 10+L 13 10) 0 low139).2
  have odd1310 : 15+2*L 18 7=(A 13 10+L 13 10)%10+(A 13 10+1)%10 := by
    simpa only [nform,h139] using
      (r.odd 13 (by decide) (by decide) 10 (by decide) (by decide))
  obtain ⟨xform,lzero⟩ := row_thirteen_scalar
    (A 13 10) (L 13 10) (L 18 7)
    (r.bounds 13 (by decide) 10).2.1 small1310 odd1310
  exact {
    tenth13 := xform
    low13 := lzero
    tenth14 := nform
    ninth15 := pform
    low15 := eone
    eighth13 := a138
    high138 := h138
    high139 := h139
    high149 := h149
    high157 := h157
    high158 := h158 }

private theorem nine_tail_of_six_eight {A L : Nat → Nat → Nat}
    (profile : SixProfile A L ∨ EightProfile A L) : NineTail A L := by
  rcases profile with six | eight
  · rcases six with ⟨_x,_l,_n,_k,a13,l13,a14,l14,a15⟩
    exact ⟨a13,l13,a14,l14,a15⟩
  · rcases eight with ⟨_x,_l,_n,_k,a13,l13,a14,l14,a15⟩ |
      ⟨_x,_l,_n,_k,a13,l13,a14,l14,a15⟩
    · exact ⟨a13,l13,a14,l14,a15⟩
    · exact ⟨a13,l13,a14,l14,a15⟩

/-- All left and shifted-Ninth premises come from the same observed arrays. -/
theorem observed_nine_tail_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (tail : NineTail A L) : Refinement A L H := by
  have left := Query22LeftBoundaryRigidity.left_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  have eighth := Query22SeventhEighthProfile.seventh_eighth_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  have a168 : A 16 8=9 := eighth.2.2.1
  have ninth := Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted values.2 inlets.2
  exact nine_tail_refinement_core r tail left a168 ninth.1

/-- Both retained EightProfile arms and SixProfile have the same necessary tail.
No extra depth-eleven Boundary premise is required. -/
theorem observed_six_eight_nine_tail_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (profile : SixProfile A L ∨ EightProfile A L) : Refinement A L H := by
  exact observed_nine_tail_refinement r values inlets (nine_tail_of_six_eight profile)

#print axioms UniformSixRelaxationProbe.Query22C0NineTailRefinement.nine_tail_refinement_core
#print axioms UniformSixRelaxationProbe.Query22C0NineTailRefinement.observed_nine_tail_refinement
#print axioms UniformSixRelaxationProbe.Query22C0NineTailRefinement.observed_six_eight_nine_tail_refinement
end UniformSixRelaxationProbe.Query22C0NineTailRefinement
