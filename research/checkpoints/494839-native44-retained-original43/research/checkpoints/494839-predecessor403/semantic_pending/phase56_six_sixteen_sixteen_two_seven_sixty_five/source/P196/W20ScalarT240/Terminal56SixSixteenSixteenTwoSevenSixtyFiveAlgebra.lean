import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenSixtyFive
open Terminal76Boundary Terminal56SixSixteenSixteenTwoSevenIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh64 (v k : Nat) : Nat := (v+1)%10+(v+k)%10
def sixth65 (w l : Nat) : Nat := (w+1)%10+(10+(w+l)/10)%10

theorem seventh64_image (v k : Nat) :
    ((step 63 [7,9,11,16,16,14,v] k).take 7).getD 6 0=seventh64 v k := by
  rfl

theorem sixth65_image (w l : Nat) :
    ((step 64 [15,9,3,14,14,10,w] l).take 6).getD 5 0=sixth65 w l := by
  rfl

private theorem seventh63_small (u j : Nat) (hu : u≤8) (hj : j≤1) :
    seventh63 u j=u+6 := by
  have quotient : (u+j)/10=0 := by omega
  have digit : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
  unfold seventh63
  rw [quotient,digit]
  change u+1+5=u+6
  omega

private theorem seventh63_nine (j : Nat) (hj : j≤1) :
    seventh63 9 j=5+j := by
  have quotient : (9+j)/10=j := by omega
  have digit : (15+j)%10=5+j := by omega
  unfold seventh63
  rw [quotient,digit]
  change 0+(5+j)=5+j
  exact Nat.zero_add _

private theorem seventh64_bounds (v k : Nat) (hv : 9≤v) (hv' : v≤14)
    (hk : k≤1) (gate : (v+k)/10=1) : seventh64 v k≤10 := by
  by_cases nine : v=9
  · have one : k=1 := by omega
    subst v k
    decide
  · have first : (v+1)%10=v-9 := by omega
    have second : (v+k)%10=v+k-10 := by omega
    unfold seventh64
    rw [first,second]
    omega

private theorem seventh64_eight (v k : Nat) (hv : 9≤v) (hv' : v≤14)
    (hk : k≤1) (gate : (v+k)/10=1) (eight : seventh64 v k=8) :
    v=13 ∧ k=1 := by
  by_cases nine : v=9
  · have one : k=1 := by omega
    subst v k
    change (0 : Nat)=8 at eight
    omega
  · have first : (v+1)%10=v-9 := by omega
    have second : (v+k)%10=v+k-10 := by omega
    unfold seventh64 at eight
    rw [first,second] at eight
    omega

private theorem sixth65_small (w l : Nat) (hw : w≤10) (hl : l≤1) :
    sixth65 w l≤9 ∧ (sixth65 w l=9 → w=8) := by
  by_cases small : w≤8
  · have quotient : (w+l)/10=0 := by omega
    have digit : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    have value : sixth65 w l=w+1 := by
      unfold sixth65
      rw [quotient,digit]
      change w+1+0=w+1
      exact Nat.add_zero _
    rw [value]
    omega
  · have choices : w=9 ∨ w=10 := by omega
    rcases choices with nine | ten
    · subst w
      have quotient : (9+l)/10=l := by omega
      have digit : (10+l)%10=l := by omega
      have value : sixth65 9 l=l := by
        unfold sixth65
        rw [quotient,digit]
        change 0+l=l
        exact Nat.zero_add _
      rw [value]
      omega
    · subst w
      have quotient : (10+l)/10=1 := by omega
      have value : sixth65 10 l=2 := by
        unfold sixth65
        rw [quotient]
        decide
      rw [value]
      decide

theorem late_profile (e g i j k l x u v w y : Nat)
    (he : e≤1) (hg : g≤1) (hi : i≤1) (hj : j≤1) (hk : k≤1) (hl : l≤1)
    (source : x=11+2*e+g)
    (image62 : u=seventh62 x i) (image63 : v=seventh63 u j)
    (image64 : w=seventh64 v k) (image65 : y=sixth65 w l)
    (gate63 : (v+k)/10=1) :
    y≤9 ∧
      (y=9 → e=1 ∧ g=0 ∧ i=1 ∧ k=1 ∧ x=13 ∧ u=7 ∧ v=13 ∧ w=8) := by
  have lowerX : 11≤x := by omega
  have upperX : x≤14 := by omega
  have firstX : x%10=x-10 := by omega
  have secondX : (x+i)%10=x+i-10 := by omega
  have relationU : u+20=2*x+i := by
    rw [image62]
    unfold seventh62
    rw [firstX,secondX]
    omega
  have upperU : u≤9 := by omega
  have notNine : u≠9 := by
    intro nine
    have smallV : v=5+j := by
      rw [image63,nine]
      exact seventh63_nine j hj
    omega
  have smallU : u≤8 := by omega
  have relationV : v=u+6 := image63.trans (seventh63_small u j smallU hj)
  have lowerV : 9≤v := by omega
  have upperV : v≤14 := by omega
  have upperW : w≤10 := by
    rw [image64]
    exact seventh64_bounds v k lowerV upperV hk gate63
  have facts65 := sixth65_small w l upperW hl
  have upperY : y≤9 := by rw [image65]; exact facts65.1
  refine ⟨upperY,?_⟩
  intro nine
  have wEight : w=8 := facts65.2 (image65.symm.trans nine)
  have picked := seventh64_eight v k lowerV upperV hk gate63
    (image64.symm.trans wEight)
  have uSeven : u=7 := by omega
  have xThirteen : x=13 := by omega
  have iOne : i=1 := by omega
  have eOne : e=1 := by omega
  have gZero : g=0 := by omega
  exact ⟨eOne,gZero,iOne,picked.2,xThirteen,uSeven,picked.1,wEight⟩

theorem high_source (y a : Nat) (hy : y≤9) (ha : a≤1)
    (gate : (y+a)/10=1) : y=9 ∧ a=1 := by
  omega

#print axioms seventh64_image
#print axioms sixth65_image
#print axioms late_profile
#print axioms high_source
end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenSixtyFive
