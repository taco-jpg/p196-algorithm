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
    by_cases small : r≤8
    · have quotient : (r+d)/10=0 := by omega
      have digit : r%10=r := Nat.mod_eq_of_lt (by omega)
      rw [quotient,digit] at image
      exact Or.inl (by omega)
    · by_cases nine : r=9
      · rw [nine] at image
        omega
      · have quotient : (r+d)/10=1 := by omega
        have digit : r%10=r-10 := by omega
        rw [quotient,digit] at image
        exact Or.inr (by omega)
  · have low : (11+L)/10=1 := by omega
    have high : (11+(r+d)/10)%10=1+(r+d)/10 := by omega
    rw [low,high] at image
    by_cases small : r≤8
    · have quotient : (r+d)/10=0 := by omega
      have digit : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
      rw [quotient,digit] at image
      exact Or.inl (by omega)
    · by_cases nine : r=9
      · rw [nine] at image
        omega
      · have quotient : (r+d)/10=1 := by omega
        have digit : (r+1)%10=r-9 := by omega
        rw [quotient,digit] at image
        exact Or.inr (by omega)

theorem twelve_preimage (r n d e L : Nat)
    (hr : r=2 ∨ r=11) (hn : n≤18) (hd : d≤1) (he : e≤1) (hL : L≤1)
    (link : d=(n+e)/10)
    (image : (n+(r+L)/10)%10+(r+d)%10=12) :
    r=2 ∧ n=9 ∧ d=1 ∧ e=1 := by
  rcases hr with rfl | rfl
  · have low : (2+L)/10=0 := by omega
    have high : (2+d)%10=2+d := Nat.mod_eq_of_lt (by omega)
    rw [low,high,Nat.add_zero] at image
    by_cases small : n≤9
    · have digit : n%10=n := Nat.mod_eq_of_lt (by omega)
      rw [digit] at image
      have nvalue : n=9 := by omega
      have done : d=1 := by omega
      exact ⟨rfl,nvalue,done,by omega⟩
    · have digit : n%10=n-10 := by omega
      rw [digit] at image
      omega
  · have low : (11+L)/10=1 := by omega
    have high : (11+d)%10=1+d := by omega
    rw [low,high] at image
    omega

#print axioms middle_r
#print axioms twelve_preimage
end W20ScalarT240.Terminal56SixSixteenSixteenTwoTwelveClosed
