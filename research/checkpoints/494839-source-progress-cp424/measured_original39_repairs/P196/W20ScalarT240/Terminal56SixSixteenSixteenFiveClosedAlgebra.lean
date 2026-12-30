import P196.W20ScalarT240.Terminal56SixSixteenSixteenFiveSixFutureAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenFiveClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seventh57_image (t b : Nat) :
    ((step 56 [14,12,6,10,16,16,11,t] b).take 7).getD 6 0=
      (t+1)%10+(11+(t+b)/10)%10 := by rfl

theorem seventh58_image (l c : Nat) :
    ((step 57 [8,9,7,8,14,9,l] c).take 7).getD 6 0=
      (l+1)%10+(l+c)%10 := by rfl

theorem seventh59_image (m d : Nat) :
    ((step 58 [16,18,14,17,9,0,m] d).take 7).getD 6 0=
      m%10+((m+d)/10)%10 := by
  change (m+0)%10+(0+(m+d)/10)%10=m%10+((m+d)/10)%10
  simp only [Nat.add_zero,Nat.zero_add]

/-- The scalar form retains every distinct actual cut. -/
theorem five_column_impossible (t b l c m d n e : Nat)
    (ht : t≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (image57 : l=(t+1)%10+(11+(t+b)/10)%10)
    (cut57 : (l+c)/10=1)
    (image58 : m=(l+1)%10+(l+c)%10)
    (image59 : n=m%10+((m+d)/10)%10)
    (cut59 : (n+e)/10=1) : False := by
  have divT : (t+b)/10≤1 := by omega
  have smallMod : (11+(t+b)/10)%10=1+(t+b)/10 := by omega
  rw [smallMod] at image57
  have lCases : l=9 ∨ l=10 ∨ l=11 := by omega
  have mBound : m≤4 := by
    rcases lCases with rfl | rfl | rfl <;> omega
  have modM : m%10=m := Nat.mod_eq_of_lt (by omega)
  have divM : (m+d)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [modM,divM] at image59
  omega

#print axioms seventh57_image
#print axioms seventh58_image
#print axioms seventh59_image
#print axioms five_column_impossible
end W20ScalarT240.Terminal56SixSixteenSixteenFiveClosed
