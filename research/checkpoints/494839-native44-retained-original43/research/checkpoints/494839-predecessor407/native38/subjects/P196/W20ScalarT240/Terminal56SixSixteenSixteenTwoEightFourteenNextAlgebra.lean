import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFourteenNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate55 (v c : Nat) :
    ((step 55 [7,6,3,5,8,8,2,10,8,7,v] c).take 11).getD 10 0=
      v%10+(v+c)%10 := by rfl

theorem coordinate56 (w d : Nat) :
    ((step 56 [14,12,6,10,16,16,5,0,17,15,w] d).take 10).getD 9 0=
      (w+1)%10+(15+(w+d)/10)%10 := by rfl

theorem coordinate57 (r e : Nat) :
    ((step 57 [8,9,7,8,14,12,5,8,14,r] e).take 10).getD 9 0=
      (r+1)%10+(r+e)%10 := by rfl

theorem coordinate58 (u f : Nat) :
    ((step 58 [16,18,14,17,9,5,11,17,9,u] f).take 10).getD 9 0=
      (u+1)%10+(9+(u+f)/10)%10 := by rfl

theorem source_upper (v c : Nat) (hv : v≤18) (hc : c≤1)
    (gate : (v+c)/10=1) :
    v%10+(v+c)%10≤17 := by
  have lower : 9≤v := by omega
  have cases : v=9 ∨ 10≤v := by omega
  rcases cases with nine | ten
  · subst v
    have cone : c=1 := by omega
    subst c
    decide
  · have quotient : v/10=1 := by omega
    omega

theorem target_upper (w d : Nat) (hw : w≤17) (hd : d≤1) :
    (w+1)%10+(15+(w+d)/10)%10≤14 := by
  have quotient : (w+d)/10≤1 := by omega
  have cases : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  rcases cases with zero | one
  · rw [zero]
    change (w+1)%10+5≤14
    have remainder := Nat.mod_lt (w+1) (by decide : 0<10)
    omega
  · rw [one]
    change (w+1)%10+6≤14
    have lower : 9≤w := by omega
    have nextQuotient : (w+1)/10=1 := by omega
    omega

theorem next58_upper (r e : Nat) (hr : r≤14) (he : e≤1)
    (gate : (r+e)/10=1) :
    (r+1)%10+(r+e)%10≤10 := by
  have lower : 9≤r := by omega
  have cases : r=9 ∨ 10≤r := by omega
  rcases cases with nine | ten
  · subst r
    have eone : e=1 := by omega
    subst e
    decide
  · have nextQuotient : (r+1)/10=1 := by omega
    omega

theorem both_high_excluded (u f v g : Nat)
    (hu : u≤10) (hf : f≤1) (hg : g≤1)
    (high58 : (u+f)/10=1)
    (image59 : v=(u+1)%10+(9+(u+f)/10)%10)
    (high59 : (v+g)/10=1) : False := by
  have cases : u=9 ∨ u=10 := by omega
  rcases cases with nine | ten
  · subst u
    rw [high58] at image59
    change v=0 at image59
    omega
  · subst u
    rw [high58] at image59
    change v=1 at image59
    omega

theorem future_eighth (f g h u r : Nat)
    (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (opposite : f+g=1)
    (image60 : u=(7+f+1)%10+(7+f+g)%10)
    (image61 : r=u%10+((u+h)/10)%10) :
    u=16+f ∧ r=7+f := by
  have cases : (f=0 ∧ g=1) ∨ (f=1 ∧ g=0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change u=16 at image60
    subst u
    have quotient : (16+h)/10=1 := by omega
    rw [quotient] at image61
    change r=7 at image61
    exact ⟨rfl,image61⟩
  · change u=17 at image60
    subst u
    have quotient : (17+h)/10=1 := by omega
    rw [quotient] at image61
    change r=8 at image61
    exact ⟨rfl,image61⟩

#print axioms coordinate55
#print axioms coordinate56
#print axioms coordinate57
#print axioms coordinate58
#print axioms source_upper
#print axioms target_upper
#print axioms next58_upper
#print axioms both_high_excluded
#print axioms future_eighth
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightFourteenNext
