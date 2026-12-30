import P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem middle_r (z r d L : Nat)
    (hz : z=2 ∨ z=11) (hr : r≤18) (hd : d≤1) (hL : L≤1)
    (image : (r+(z+L)/10)%10+(z+(r+d)/10)%10=4) :
    r=2 ∨ r=11 := by
  have bound : (r+d)/10≤1 := by omega
  rcases hz with rfl | rfl
  · have low : (2+L)/10=0 := by omega
    have high : (2+(r+d)/10)%10=2+(r+d)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [low,high,Nat.add_zero] at image
    omega
  · have low : (11+L)/10=1 := by omega
    have high : (11+(r+d)/10)%10=1+(r+d)/10 := by omega
    rw [low,high] at image
    omega

theorem twelve_preimage (r n d e L : Nat)
    (hr : r=2 ∨ r=11) (hn : n≤18) (hd : d≤1) (he : e≤1) (hL : L≤1)
    (link : d=(n+e)/10)
    (image : (n+(r+L)/10)%10+(r+d)%10=12) :
    r=2 ∧ n=9 ∧ d=1 ∧ e=1 := by
  rcases hr with rfl | rfl
  · have low : (2+L)/10=0 := by omega
    have high : (2+d)%10=2+d := Nat.mod_eq_of_lt (by omega)
    rw [low,high,Nat.add_zero] at image
    omega
  · have low : (11+L)/10=1 := by omega
    have high : (11+d)%10=1+d := by omega
    rw [low,high] at image
    omega

#print axioms middle_r
#print axioms twelve_preimage
end W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed
