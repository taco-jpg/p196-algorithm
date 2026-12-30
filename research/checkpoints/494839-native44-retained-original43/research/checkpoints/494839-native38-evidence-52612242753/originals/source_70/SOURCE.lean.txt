import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosedAlgebra

namespace W20ScalarT240.Terminal53SixFourTenNinthSource
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem ten_preimage (r n d e L : Nat)
    (hr : r=2 ∨ r=11) (hn : n≤18) (hd : d≤1) (he : e≤1) (hL : L≤1)
    (link : d=(n+e)/10)
    (image : (n+(r+L)/10)%10+(r+d)%10=10) :
    n=8 ∨ n=17 := by
  rcases hr with rfl | rfl
  · have low : (2+L)/10=0 := by omega
    have high : (2+d)%10=2+d := Nat.mod_eq_of_lt (by omega)
    rw [low,high,Nat.add_zero] at image
    have q : (n+e)/10=0 ∨ (n+e)/10=1 := by omega
    rcases q with q | q <;> omega
  · have low : (11+L)/10=1 := by omega
    have high : (11+d)%10=1+d := by omega
    rw [low,high] at image
    have q : (n+e)/10=0 ∨ (n+e)/10=1 := by omega
    rcases q with q | q <;> omega

theorem ninth_lower (n p f L : Nat)
    (hn : n=8 ∨ n=17) (hp : p≤18) (hf : f≤1) (hL : L≤1) :
    7≤(p+(n+L)/10)%10+(n+(p+f)/10)%10 := by
  have q : (p+f)/10≤1 := by omega
  rcases hn with rfl | rfl
  · have high : (8+(p+f)/10)%10=8+(p+f)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [high]
    omega
  · have high : (17+(p+f)/10)%10=7+(p+f)/10 := by omega
    rw [high]
    omega

#print axioms ten_preimage
#print axioms ninth_lower
end W20ScalarT240.Terminal53SixFourTenNinthSource
