import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth57
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate59 (f g v : Nat) (hf : f≤1) :
    ((step 59 [15,16,14,13,7,15,7,10,7+f,v] g).take 10).getD 9 0=
      v%10+(v+g)%10 := by
  have cases : f=0 ∨ f=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem coordinate60 (f d w : Nat) (hf : f≤1) :
    ((step 60 [11,14,10,7,16,10,16,0,16+f,w] d).take 9).getD 8 0=
      (w+1)%10+(16+f+(w+d)/10)%10 := by
  have cases : f=0 ∨ f=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem high_source (r e f u : Nat) (hr : r≤14) (he : e≤1) (hf : f≤1)
    (gate57 : (r+e)/10=1)
    (image58 : u=(r+1)%10+(r+e)%10)
    (gate58 : (u+f)/10=1) : r=14 := by
  have lower : 9≤r := by omega
  have cases : r=9 ∨ 10≤r := by omega
  rcases cases with nine | ten
  · subst r
    have eone : e=1 := by omega
    subst e
    change u=0 at image58
    omega
  · have quotient : (r+1)/10=1 := by omega
    omega

theorem low_nine_excluded (e g d h u v w k : Nat)
    (he : e≤1) (hg : g≤1) (hd : d≤1) (hh : h≤1)
    (gate57 : (9+e)/10=1)
    (image58 : u=(9+1)%10+(9+e)%10)
    (image59 : v=(u+1)%10+9)
    (image60 : w=v%10+(v+g)%10)
    (image61 : k=(w+1)%10+(16+(w+d)/10)%10)
    (gate61 : (k+h)/10=1) : False := by
  have eone : e=1 := by omega
  subst e
  change u=0 at image58
  subst u
  change v=10 at image59
  subst v
  simp only [Nat.reduceMod, Nat.zero_add] at image60
  have wvalue : w=g := by omega
  have quotient : (w+d)/10=0 := by omega
  rw [quotient] at image61
  change k=(w+1)%10+6 at image61
  have remainder : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
  rw [remainder] at image61
  omega

theorem low_fourteen_excluded (e f g d h u v w k : Nat)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hd : d≤1) (hh : h≤1)
    (image58 : u=(14+1)%10+(14+e)%10)
    (gate58 : (u+f)/10=0)
    (image59 : v=(u+1)%10+9)
    (gate59 : (v+g)/10=1)
    (image60 : w=v%10+(v+g)%10)
    (image61 : k=(w+1)%10+(16+(w+d)/10)%10)
    (gate61 : (k+h)/10=1) : False := by
  change u=5+(14+e)%10 at image58
  have quotient58 : (14+e)/10=1 := by omega
  have uvalue : u=9 := by omega
  rw [uvalue] at image59
  change v=9 at image59
  subst v
  have gone : g=1 := by omega
  subst g
  change w=9 at image60
  subst w
  simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at image61
  have quotient60 : (9+d)/10≤1 := by omega
  have quotient61 : (16+(9+d)/10)/10=1 := by omega
  omega

theorem low_source (r e f g d h u v w k : Nat)
    (lower : 9≤r) (upper : r≤14)
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hd : d≤1) (hh : h≤1)
    (gate57 : (r+e)/10=1)
    (image58 : u=(r+1)%10+(r+e)%10)
    (gate58 : (u+f)/10=0)
    (image59 : v=(u+1)%10+9)
    (gate59 : (v+g)/10=1)
    (image60 : w=v%10+(v+g)%10)
    (image61 : k=(w+1)%10+(16+(w+d)/10)%10)
    (gate61 : (k+h)/10=1) : 10≤r ∧ r≤13 := by
  have notNine : r≠9 := by
    intro nine
    subst r
    exact low_nine_excluded e g d h u v w k he hg hd hh
      gate57 image58 image59 image60 image61 gate61
  have notFourteen : r≠14 := by
    intro fourteen
    subst r
    exact low_fourteen_excluded e f g d h u v w k he hf hg hd hh
      image58 gate58 image59 gate59 image60 image61 gate61
  omega

theorem high_future (e g d u v w k : Nat)
    (he : e≤1) (hg : g≤1) (hd : d≤1)
    (image58 : u=(14+1)%10+(14+e)%10)
    (image59 : v=(u+1)%10)
    (image60 : w=v%10+(v+g)%10)
    (image61 : k=(w+1)%10+(17+(w+d)/10)%10) :
    k=8+2*e+g := by
  have cases : e=0 ∨ e=1 := by omega
  rcases cases with rfl | rfl
  · change u=9 at image58
    subst u
    change v=0 at image59
    subst v
    simp only [Nat.reduceMod, Nat.zero_add] at image60
    have wvalue : w=g := by omega
    have quotient : (w+d)/10=0 := by omega
    rw [quotient] at image61
    change k=(w+1)%10+7 at image61
    have remainder : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [remainder] at image61
    omega
  · change u=10 at image58
    subst u
    change v=1 at image59
    subst v
    change w=1+(1+g)%10 at image60
    have wvalue : w=2+g := by omega
    have quotient : (w+d)/10=0 := by omega
    rw [quotient] at image61
    change k=(w+1)%10+7 at image61
    have remainder : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [remainder] at image61
    omega

#print axioms coordinate59
#print axioms coordinate60
#print axioms high_source
#print axioms low_nine_excluded
#print axioms low_fourteen_excluded
#print axioms low_source
#print axioms high_future
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightTenth57
