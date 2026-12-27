import P196.UniformSixRelaxationProbe.Query22C0HighPairEleventhLifts
import P196.UniformSixRelaxationProbe.Query22C0ThreeNinthCore
import P196.UniformSixRelaxationProbe.Query22C0LaterBoundaryCore

/-! Refine the surviving high-seven arm using the same-array eleventh boundary.
The existing ThreeNinth core and SevenLifts classification are reused. The
nine-valued A(10,11) arm is excluded; the zero-valued arm fixes the actual
L(18,7) and additional row10--12 ports. The remaining L(12,11) is not fixed.
Only explicit low10/high11/update11 laws are added: no low11, depth12
update, full shifted24 observation, hidden period, or realization claim. -/
namespace UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
open Query22C0HighPairEleventhLifts
open Query22C0ThreeNinthRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem small_high (a u h : Nat) (ha : a≤8) (hu : u≤1)
    (eqn : h=(a+u)/10) : h=0 := by
  omega

private theorem thirteen_high (u h : Nat) (hu : u≤1)
    (eqn : h=(13+u)/10) : h=1 := by
  omega

private theorem nine_impossible (b j k n : Nat) (hj : j≤1) (hk : k≤1)
    (low : 1=(9+j)/10)
    (odd : n=(9+j)%10+9%10)
    (even : 5+b=(13+k)%10+(n+1)%10) : False := by
  have jone : j=1 := by omega
  have nnine : n=9 := by
    rw [jone] at odd
    omega
  have first : (13+k)%10=3+k := by omega
  rw [nnine,first] at even
  omega

private theorem nine_arm_excluded (b u j k n v : Nat)
    (hj : j≤1) (hk : k≤1)
    (low : 1=(u+j)/10)
    (odd : n=(u+j)%10+u%10)
    (even : 5+b=(13+k)%10+(n+1)%10)
    (prior : u=(9+1)%10+v%10) : False := by
  have rem_bound : v%10<10 := Nat.mod_lt v (by decide)
  have unine : u=9 := by omega
  exact nine_impossible b j k n hj hk
    (by simpa only [unine] using low)
    (by simpa only [unine] using odd) even

private theorem zero_arm_exact (b u j k n e t q : Nat)
    (hj : j≤1) (hk : k≤1) (he : e≤1) (ht : t≤1) (hq : q≤18)
    (low : 1=(u+j)/10)
    (odd : n=(u+j)%10+u%10)
    (next_low : k=(n+e)/10)
    (even : 5+b=(13+k)%10+(n+1)%10)
    (prior : u=t%10+q%10) :
    b=0 ∧ t=1 ∧ q=9 ∧ u=10 ∧ j=1 ∧ k=0 ∧ n=1 := by
  have tmod : t%10=t := Nat.mod_eq_of_lt (by omega)
  have qbound : q%10<10 := Nat.mod_lt q (by decide)
  have lower : 9≤u := by omega
  have upper : u≤10 := by omega
  have not_nine : u≠9 := by
    intro unine
    exact nine_impossible b j k n hj hk
      (by simpa only [unine] using low)
      (by simpa only [unine] using odd) even
  have uten : u=10 := by omega
  have jrem : (10+j)%10=j := by omega
  have nequals : n=j := by
    rw [uten,jrem] at odd
    omega
  have kzero : k=0 := by
    rw [nequals] at next_low
    omega
  have last : (j+1)%10=j+1 := by omega
  have reduced : 5+b=4+j := by
    rw [kzero,nequals,last] at even
    omega
  have bzero : b=0 := by omega
  have jone : j=1 := by omega
  have none : n=1 := by omega
  have tone : t=1 := by omega
  have qnine : q=9 := by omega
  exact ⟨bzero,tone,qnine,uten,jone,kzero,none⟩

private theorem select_seven {A L H : Nat → Nat → Nat}
    (selected : A 9 10=7) (p : HighPairEleventhProfile A L H) :
    SevenProfile A L ∧ SevenLifts A L := by
  rcases p with five | six | seven | eight
  · exact False.elim ((by decide : (7 : Nat)≠5) (selected.symm.trans five.1))
  · exact False.elim ((by decide : (7 : Nat)≠6) (selected.symm.trans six.1))
  · exact seven.2.2
  · exact False.elim ((by decide : (7 : Nat)≠8) (selected.symm.trans eight.1))

/-- The retained high-seven lift, with actual row10--12 ports and no condition
on L(12,11). The existing ThreeNinth profile remains a separate conjunct. -/
def SevenEleventhPorts (A L : Nat → Nat → Nat) : Prop :=
  A 9 11=10 ∧ L 9 11=0 ∧ A 10 11=0 ∧ L 10 10=0 ∧
  L 18 7=0 ∧ L 10 11=1 ∧ A 10 12=9 ∧
  A 11 11=10 ∧ L 11 11=1 ∧ L 12 10=0 ∧ A 12 11=1

def RefinedSevenEleventhProfile (A L : Nat → Nat → Nat) : Prop :=
  RefinedThreeProfile A L ∧ SevenEleventhPorts A L

def SelectedSevenEleventhProfile (A L : Nat → Nat → Nat) : Prop :=
  A 9 10=7 ∧ L 9 10=1 ∧ RefinedSevenEleventhProfile A L

/-- The exact additional Boundary is explicit. The supplied necessary
classifications are reused, and both old x=6 lift arms are considered. -/
theorem seven_eleventh_refinement_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (extra : Query22ShiftedTenthBoundary.Boundary A L H)
    (refined : RefinedThreeProfile A L) (lifts : SevenLifts A L) :
    RefinedSevenEleventhProfile A L := by
  have original := refined
  have a1110 : A 11 10=6 := refined.1.1
  have l1110 : L 11 10=1 := refined.1.2.1
  have a1210 : A 12 10=13 := refined.1.2.2.1
  have a1310 : A 13 10=5+L 18 7 := refined.2.2.1
  have high1110 : H 11 10=(A 11 10+H 11 9)/10 :=
    r.high 11 (by decide) 10 (by decide) (by decide)
  have h1110 : H 11 10=0 :=
    small_high 6 (H 11 9) (H 11 10) (by decide)
      (r.bounds 11 (by decide) 9).2.2
      (by simpa only [a1110] using high1110)
  have high1210 : H 12 10=(A 12 10+H 12 9)/10 :=
    r.high 12 (by decide) 10 (by decide) (by decide)
  have h1210 : H 12 10=1 :=
    thirteen_high (H 12 9) (H 12 10) (r.bounds 12 (by decide) 9).2.2
      (by simpa only [a1210] using high1210)
  have low1110 : L 11 10=(A 11 11+L 11 11)/10 :=
    extra.low10 11 (by decide)
  have low : 1=(A 11 11+L 11 11)/10 := by
    simpa only [l1110] using low1110
  have odd1111 : A 12 11=(A 11 11+L 11 11)%10+(A 11 11+H 11 10)%10 :=
    extra.odd11 11 (by decide) (by decide)
  have odd : A 12 11=(A 11 11+L 11 11)%10+(A 11 11)%10 := by
    simpa only [h1110,Nat.add_zero] using odd1111
  have low1210 : L 12 10=(A 12 11+L 12 11)/10 :=
    extra.low10 12 (by decide)
  have even1210 : A 13 10=(A 12 10+L 12 10)%10+(A 12 11+H 12 10)%10 :=
    r.even 12 (by decide) (by decide) 10 (by decide) (by decide)
  have even : 5+L 18 7=(13+L 12 10)%10+(A 12 11+1)%10 := by
    simpa only [a1310,a1210,h1210] using even1210
  have even1011 : A 11 11=(A 10 11+L 10 11)%10+(A 10 12+H 10 11)%10 :=
    extra.even11 10 (by decide) (by decide)
  rcases lifts with first | second
  · exact False.elim ((by decide : (6 : Nat)≠5) (a1110.symm.trans first.1))
  · rcases second.2 with good | bad
    · rcases good with ⟨a,l,m,g⟩
      have high1011 : H 10 11=(A 10 11+H 10 10)/10 :=
        extra.high11 10 (by decide)
      have h1011 : H 10 11=0 :=
        small_high 0 (H 10 10) (H 10 11) (by decide)
          (r.bounds 10 (by decide) 10).2.2
          (by simpa only [m] using high1011)
      have forced := zero_arm_exact
        (L 18 7) (A 11 11) (L 11 11) (L 12 10) (A 12 11)
        (L 12 11) (L 10 11) (A 10 12)
        (r.bounds 11 (by decide) 11).2.1 (r.bounds 12 (by decide) 10).2.1
        (r.bounds 12 (by decide) 11).2.1 (r.bounds 10 (by decide) 11).2.1
        (r.bounds 10 (by decide) 12).1 low odd low1210 even
        (by simpa only [m,h1011,Nat.zero_add,Nat.add_zero] using even1011)
      rcases forced with ⟨b,t,q,u,j,k,n⟩
      exact ⟨original,a,l,m,g,b,t,q,u,j,k,n⟩
    · rcases bad with ⟨_a,_l,m,t,_g⟩
      exact False.elim (nine_arm_excluded
        (L 18 7) (A 11 11) (L 11 11) (L 12 10) (A 12 11)
        (A 10 12+H 10 11)
        (r.bounds 11 (by decide) 11).2.1 (r.bounds 12 (by decide) 10).2.1
        low odd even (by simpa only [m,t] using even1011))

/-- The observed input pair (7,1) remains explicit. Shift12 Left and
RowFour suppliers use the same arrays; no full shift24 window is assumed. -/
theorem observed_c0_seven_eleventh_refinement {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (az : A 9 10=7) (lf : L 9 10=1)
    (extra : Query22ShiftedTenthBoundary.Boundary A L H) :
    SelectedSevenEleventhProfile A L := by
  have selected : HighPairCases A L := Or.inr (Or.inr (Or.inl ⟨az,lf⟩))
  have lifted := observed_c0_high_pair_eleventh_lifts r values inlets zero selected extra
  have seven := select_seven az lifted
  have left := Query22LeftBoundaryRigidity.left_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  have boundary := (Query22NinthDepthBoundaryProfile.ninth_depth_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted values.2 inlets.2).1
  have three := Query22C0LaterBoundaryExclusion.seven_profile_second
    r left boundary seven.1
  have refined := three_ninth_refinement_core r three left boundary
  exact ⟨az,lf,seven_eleventh_refinement_core r extra refined seven.2⟩

#print axioms UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement.seven_eleventh_refinement_core
#print axioms UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement.observed_c0_seven_eleventh_refinement
end UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement
