import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem source56_sixth_image (v c : Nat) :
    ((step 55 [7,6,3,5,8,v] c).take 6).getD 5 0=
      v%10+(v+c)%10 := by rfl

theorem sixteen_preimage (v c : Nat) (hv : v≤18) (hc : c≤1)
    (cut5 : (v+c)/10=0) (image : v%10+(v+c)%10=16) :
    v=8 ∧ c=0 := by
  have smallSum : v+c<10 := by omega
  have smallV : v<10 := by omega
  rw [Nat.mod_eq_of_lt smallV,Nat.mod_eq_of_lt smallSum] at image
  omega

theorem seventh56_image (p c : Nat) :
    ((step 55 [7,6,3,5,8,8,p] c).take 7).getD 6 0=
      p%10+(p+c)%10 := by rfl

theorem seventh56_selection (p c : Nat) (hc : c≤1)
    (cut6 : (p+c)/10=0) :
    p≤9 ∧ p%10+(p+c)%10=2*p+c ∧ 2*p+c≤18 := by
  have smallSum : p+c<10 := by omega
  have smallP : p<10 := by omega
  rw [Nat.mod_eq_of_lt smallP,Nat.mod_eq_of_lt smallSum]
  omega

theorem sixth57_image (s d : Nat) :
    ((step 56 [14,12,6,10,16,16,s] d).take 6).getD 5 0=
      (s+1)%10+(16+(s+d)/10)%10 := by rfl

theorem sixth57_upper (s d : Nat) (hs : s≤18) (hd : d≤1) :
    (s+1)%10+(16+(s+d)/10)%10≤16 := by
  have quotient : (s+d)/10≤1 := by omega
  have reflected : (16+(s+d)/10)%10=6+(s+d)/10 := by omega
  rw [reflected]
  have remainder := Nat.mod_lt (s+1) (by decide : 0<10)
  omega

theorem fifth57_value (t : Nat) (ht : t≤1) :
    ((step 56 [14,12,6,10,16,16] t).take 5).getD 4 0=14 := by
  have quotient : (16+t)/10=1 := by omega
  change (16+1)%10+(16+(16+t)/10)%10=14
  simpa only [quotient] using
    (rfl : (16+1)%10+(16+1)%10=14)

#print axioms source56_sixth_image
#print axioms sixteen_preimage
#print axioms seventh56_image
#print axioms seventh56_selection
#print axioms sixth57_image
#print axioms sixth57_upper
#print axioms fifth57_value
end W20ScalarT240.Terminal56SixSixteenSixteenIncoming
