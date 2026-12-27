import P196.UniformSixRelaxationProbe.Query22C0LaterEleventhScalar
import P196.UniformSixRelaxationProbe.Query22C0NineTailRefinement
import P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift
import P196.UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts

/-! SAME-array refinement of the A(11,10)=15 EightProfile arm.
The existing later_twelve_modes and fifteen_preimages are reused, together
with the original middle-four/high-eight lifts and the NineTail refinement.
Boundary is explicit. The actual b=L(18,7) and every original profile are
retained; no low11, depth12 update, hidden period, or full shift24 is assumed. -/
namespace UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
open Query22C0MiddlePairContinuation
open Query22C0MiddlePairEleventhLift
open Query22C0HighPairEleventhLifts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem small_high (a u h : Nat) (ha : a≤8) (hu : u≤1)
    (eqn : h=(a+u)/10) : h=0 := by
  omega

private theorem large_high (a u h : Nat) (lower : 10≤a) (upper : a≤18)
    (hu : u≤1) (eqn : h=(a+u)/10) : h=1 := by
  omega

private theorem earlier_lower (m t q h u : Nat) (ht : t≤1)
    (shape : m=7 ∨ m=16)
    (step : u=(m+t)%10+(q+h)%10) : 6≤u := by
  rcases shape with seven | sixteen
  · have first : (7+t)%10=7+t := Nat.mod_eq_of_lt (by omega)
    rw [seven,first] at step
    omega
  · have first : (16+t)%10=6+t := by omega
    rw [sixteen,first] at step
    omega

private theorem retain_later_mode (b k n u j : Nat) (hb : b≤1) (lower : 6≤u)
    (preimages :
      (k=0 ∧ u=2+b ∧ j+b=1 ∧ n=6+b) ∨
      (k=1 ∧ u=7 ∧ j=b ∧ n=15+b)) :
    k=1 ∧ u=7 ∧ j=b ∧ n=15+b := by
  rcases preimages with short | long
  · rcases short with ⟨_k,uform,_j,_n⟩
    omega
  · exact long

private theorem seven_residues (t q : Nat) (ht : t≤1) (hq : q≤18)
    (step : 7=(7+t)%10+q%10) :
    t=0 ∧ (q=0 ∨ q=10) := by
  have first : (7+t)%10=7+t := Nat.mod_eq_of_lt (by omega)
  rw [first] at step
  have tzero : t=0 := by omega
  have residue : q%10=0 := by omega
  exact ⟨tzero,by omega⟩

private theorem sixteen_residues (t q : Nat) (ht : t≤1) (hq : q≤18)
    (step : 7=(16+t)%10+(q+1)%10) :
    (t=0 ∧ (q=0 ∨ q=10)) ∨ (t=1 ∧ q=9) := by
  have first : (16+t)%10=6+t := by omega
  rw [first] at step
  by_cases zero : t=0
  · have residue : (q+1)%10=1 := by omega
    exact Or.inl ⟨zero,by omega⟩
  · have one : t=1 := by omega
    have residue : (q+1)%10=0 := by omega
    exact Or.inr ⟨one,by omega⟩

private theorem fifteen_values {A L : Nat → Nat → Nat}
    (p : EightProfile A L) (x : A 11 10=15) :
    L 11 10=0 ∧ A 12 10=10 := by
  rcases p with ten | fifteen
  · exact False.elim ((by decide : (15 : Nat)≠10) (x.symm.trans ten.1))
  · exact ⟨fifteen.2.1,fifteen.2.2.1⟩

private theorem select_four {A L : Nat → Nat → Nat}
    (selected : A 9 10=4) (p : MiddleEleventhProfile A L) :
    EightProfile A L ∧ FourLiftCases A L := by
  rcases p with two | four
  · exact False.elim ((by decide : (4 : Nat)≠2) (selected.symm.trans two.1))
  · exact four.2.2

private theorem middle_fifteen_earlier {A L : Nat → Nat → Nat}
    (x : A 11 10=15) (p : FourLiftCases A L) :
    A 10 11=7 ∨ A 10 11=16 := by
  rcases p with ten | seven | sixteen
  · exact False.elim ((by decide : (15 : Nat)≠10) (x.symm.trans ten.1))
  · rcases seven with ⟨_x,_a,_l,m,_g,_edge_l,_edge_a⟩
    exact Or.inl m
  · rcases sixteen with ⟨_x,_a,_l,m,_g⟩
    exact Or.inr m

private theorem select_eight {A L H : Nat → Nat → Nat}
    (selected : A 9 10=8) (p : HighPairEleventhProfile A L H) :
    EightProfile A L ∧ EightLifts A L := by
  rcases p with five | six | seven | eight
  · exact False.elim ((by decide : (8 : Nat)≠5) (selected.symm.trans five.1))
  · exact False.elim ((by decide : (8 : Nat)≠6) (selected.symm.trans six.1))
  · exact False.elim ((by decide : (8 : Nat)≠7) (selected.symm.trans seven.1))
  · exact eight.2.2

private theorem high_fifteen_earlier {A L : Nat → Nat → Nat}
    (x : A 11 10=15) (p : EightLifts A L) : A 10 11=7 := by
  rcases p with ten | fifteen
  · exact False.elim ((by decide : (15 : Nat)≠10) (x.symm.trans ten.1))
  · rcases fifteen with ⟨_x,_a,_l,m,_g⟩
    exact m

/-- The actual bit b=L(18,7) is retained in both later rows. -/
def FifteenLaterPorts (A L : Nat → Nat → Nat) : Prop :=
  A 11 11=7 ∧ L 11 11=L 18 7 ∧ L 12 10=1 ∧ A 12 11=15+L 18 7

/-- Residues remain correlated with the original A(10,11)=7 or16 arm. -/
def FifteenNextModes (A L : Nat → Nat → Nat) : Prop :=
  (A 10 11=7 ∧ L 10 11=0 ∧ (A 10 12=0 ∨ A 10 12=10)) ∨
  (A 10 11=16 ∧
    ((L 10 11=0 ∧ (A 10 12=0 ∨ A 10 12=10)) ∨
      (L 10 11=1 ∧ A 10 12=9)))

def FifteenProfile (A L H : Nat → Nat → Nat) : Prop :=
  EightProfile A L ∧ A 11 10=15 ∧ Query22C0NineTailRefinement.Refinement A L H ∧
  FifteenLaterPorts A L ∧ FifteenNextModes A L

def MiddleFourFifteenProfile (A L H : Nat → Nat → Nat) : Prop :=
  A 9 10=4 ∧ L 9 10=0 ∧ FourLiftCases A L ∧ FifteenProfile A L H

def HighEightFifteenProfile (A L H : Nat → Nat → Nat) : Prop :=
  A 9 10=8 ∧ L 9 10=1 ∧ EightLifts A L ∧ FifteenProfile A L H ∧
  A 10 11=7 ∧ L 10 11=0 ∧ (A 10 12=0 ∨ A 10 12=10)

/-- Reuse the exact scalar4 preimages. The only discarded later mode is
k=0,u=2+b, contradicted by the actual preceding even11 update. -/
theorem fifteen_eleventh_refinement_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (p : EightProfile A L) (x : A 11 10=15)
    (tail : Query22C0NineTailRefinement.Refinement A L H)
    (earlier : A 10 11=7 ∨ A 10 11=16) : FifteenProfile A L H := by
  obtain ⟨l1110,a1210⟩ := fifteen_values p x
  have high1210 : H 12 10=(A 12 10+H 12 9)/10 :=
    r.high 12 (by decide) 10 (by decide) (by decide)
  have h1210 : H 12 10=1 :=
    large_high 10 (H 12 9) (H 12 10) (by decide) (by decide)
      (r.bounds 12 (by decide) 9).2.2
      (by simpa only [a1210] using high1210)
  have low1210 : L 12 10=(A 12 11+L 12 11)/10 :=
    extra.low10 12 (by decide)
  have even1210 : A 13 10=(A 12 10+L 12 10)%10+(A 12 11+H 12 10)%10 :=
    r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have modes := Query22C0LaterEleventhScalar.later_twelve_modes
    (L 18 7) 10 (L 12 10) (A 12 11) (L 12 11)
    (r.bounds 18 (by decide) 7).2.1 (Or.inr rfl)
    (r.bounds 12 (by decide) 10).2.1 (r.bounds 12 (by decide) 11).2.1
    (r.bounds 12 (by decide) 11).1 low1210
    (by simpa only [tail.tenth13,a1210,h1210] using even1210)
  have high1110 : H 11 10=(A 11 10+H 11 9)/10 :=
    r.high 11 (by decide) 10 (by decide) (by decide)
  have h1110 : H 11 10=1 :=
    large_high 15 (H 11 9) (H 11 10) (by decide) (by decide)
      (r.bounds 11 (by decide) 9).2.2
      (by simpa only [x] using high1110)
  have low1110 : L 11 10=(A 11 11+L 11 11)/10 :=
    extra.low10 11 (by decide)
  have odd1111 : A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 10)%10 :=
    extra.odd11 11 (by decide) (by decide)
  have preimages := Query22C0LaterEleventhScalar.fifteen_preimages
    (L 18 7) (L 12 10) (A 12 11) (A 11 11) (L 11 11)
    (r.bounds 18 (by decide) 7).2.1 (r.bounds 11 (by decide) 11).2.1 modes
    (by simpa only [l1110] using low1110)
    (by simpa only [h1110] using odd1111)
  have even1011 : A 11 11=(A 10 11+L 10 11)%10+(A 10 12+H 10 11)%10 :=
    extra.even11 10 (by decide) (by decide)
  have lower : 6≤A 11 11 :=
    earlier_lower (A 10 11) (L 10 11) (A 10 12) (H 10 11) (A 11 11)
      (r.bounds 10 (by decide) 11).2.1 earlier even1011
  obtain ⟨k,u,j,n⟩ := retain_later_mode
    (L 18 7) (L 12 10) (A 12 11) (A 11 11) (L 11 11)
    (r.bounds 18 (by decide) 7).2.1 lower preimages
  have high1011 : H 10 11=(A 10 11+H 10 10)/10 :=
    extra.high11 10 (by decide)
  have next : FifteenNextModes A L := by
    rcases earlier with seven | sixteen
    · have h1011 : H 10 11=0 :=
        small_high 7 (H 10 10) (H 10 11) (by decide)
          (r.bounds 10 (by decide) 10).2.2
          (by simpa only [seven] using high1011)
      have residues := seven_residues (L 10 11) (A 10 12)
        (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 12).1
        (by simpa only [u,seven,h1011,Nat.add_zero] using even1011)
      exact Or.inl ⟨seven,residues⟩
    · have h1011 : H 10 11=1 :=
        large_high 16 (H 10 10) (H 10 11) (by decide) (by decide)
          (r.bounds 10 (by decide) 10).2.2
          (by simpa only [sixteen] using high1011)
      have residues := sixteen_residues (L 10 11) (A 10 12)
        (r.bounds 10 (by decide) 11).2.1 (r.bounds 10 (by decide) 12).1
        (by simpa only [u,sixteen,h1011] using even1011)
      exact Or.inr ⟨sixteen,residues⟩
  exact ⟨p,x,tail,⟨u,j,k,n⟩,next⟩

/-- Middle input (4,0) retains both old x=15 lifts, including its row8 edge
constraints, together with the same actual NineTail and new later modes. -/
theorem observed_middle_four_fifteen_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=4) (lf : L 9 10=0) (x : A 11 10=15) :
    MiddleFourFifteenProfile A L H := by
  have selected : MiddlePairCases A L := Or.inr (Or.inr ⟨az,lf⟩)
  have observed := observed_c0_middle_pair_eleventh r extra values inlets zero selected
  have four := select_four az observed
  have tail := Query22C0NineTailRefinement.observed_six_eight_nine_tail_refinement
    r values inlets (Or.inr four.1)
  have earlier := middle_fifteen_earlier x four.2
  exact ⟨az,lf,four.2,fifteen_eleventh_refinement_core r extra four.1 x tail earlier⟩

/-- High input (8,1) retains its old lift and only the seven-valued earlier
arm. The actual bit L(18,7) remains free in the shared later profile. -/
theorem observed_high_eight_fifteen_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (values : Values A) (inlets : Inlets L) (zero : L 9 9=0)
    (az : A 9 10=8) (lf : L 9 10=1) (x : A 11 10=15) :
    HighEightFifteenProfile A L H := by
  have selected : HighPairCases A L := Or.inr (Or.inr (Or.inr ⟨az,lf⟩))
  have observed := observed_c0_high_pair_eleventh_lifts r values inlets zero selected extra
  have eight := select_eight az observed
  have tail := Query22C0NineTailRefinement.observed_six_eight_nine_tail_refinement
    r values inlets (Or.inr eight.1)
  have seven : A 10 11=7 := high_fifteen_earlier x eight.2
  have refined := fifteen_eleventh_refinement_core r extra eight.1 x tail (Or.inl seven)
  have residue : L 10 11=0 ∧ (A 10 12=0 ∨ A 10 12=10) := by
    rcases refined.2.2.2.2 with arm7 | arm16
    · exact arm7.2
    · exact False.elim ((by decide : (7 : Nat)≠16) (seven.symm.trans arm16.1))
  exact ⟨az,lf,eight.2,refined,seven,residue.1,residue.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement.fifteen_eleventh_refinement_core
#print axioms UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement.observed_middle_four_fifteen_refinement
#print axioms UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement.observed_high_eight_fifteen_refinement
end UniformSixRelaxationProbe.Query22C0FifteenEleventhRefinement
