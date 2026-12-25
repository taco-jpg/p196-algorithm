import Std

namespace W20ScalarT240.Terminal17TailScalarSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase18_seven_sixteen_to_sixteen (s x c : Nat)
    (hs : s=7 ∨ s=16) (hx : x≤18) (hc : c≤1)
    (he : (x+s/10)%10+(s+(x+c)/10)%10=16) :
    (x=9 ∧ c=0) ∨ x=18 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase18_nine_eighteen_next_lower (x z c H L U : Nat)
    (hx : (x=9 ∧ H=0) ∨ x=18) (hz : z≤18) (hc : c≤1)
    (step : H=(z+c)/10)
    (he : (z+L)%10+(x+(z+c)/10)%10=U) : 8≤U := by
  rcases hx with nine | eighteen
  · have quotient : (z+c)/10=0 := by omega
    rw [nine.1,quotient] at he
    omega
  · have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [eighteen,bit] at he <;> omega

private theorem phase18_seven_sixteen_to_eleven (u x c : Nat)
    (hu : u=7 ∨ u=16) (hx : x≤18) (hc : c≤1)
    (he : (x+u/10)%10+(u+(x+c)/10)%10=11) : x=4 ∨ x=13 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hu with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem four_thirteen_output_upper (r z c L U : Nat)
    (hr : r=4 ∨ r=13) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(r+(z+c)/10)%10=U) : U≤14 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

theorem sixteen_next_lower (S x y c d : Nat)
    (hS : S=7 ∨ S=16) (hx : x≤18) (hy : y≤18)
    (hc : c≤1) (hd : d≤1)
    (h16 : (x+S/10)%10+(S+(x+c)/10)%10=16)
    (step : c=(y+d)/10) :
    8≤(y+(x+S/10)/10)%10+(x+(y+d)/10)%10 := by
  have domain := phase18_seven_sixteen_to_sixteen S x c hS hx hc h16
  exact phase18_nine_eighteen_next_lower x y d c ((x+S/10)/10)
    ((y+(x+S/10)/10)%10+(x+(y+d)/10)%10) domain hy hd step rfl

theorem eleven_next_domain_upper (S x y c d : Nat)
    (hS : S=7 ∨ S=16) (hx : x≤18) (hy : y≤18)
    (hc : c≤1) (hd : d≤1)
    (h11 : (x+S/10)%10+(S+(x+c)/10)%10=11) :
    (x=4 ∨ x=13) ∧
    (y+(x+S/10)/10)%10+(x+(y+d)/10)%10≤14 := by
  have domain := phase18_seven_sixteen_to_eleven S x c hS hx hc h11
  exact ⟨domain, four_thirteen_output_upper x y d ((x+S/10)/10)
    ((y+(x+S/10)/10)%10+(x+(y+d)/10)%10) domain hy hd rfl⟩

#print axioms phase18_seven_sixteen_to_sixteen
#print axioms phase18_nine_eighteen_next_lower
#print axioms phase18_seven_sixteen_to_eleven
#print axioms four_thirteen_output_upper
#print axioms sixteen_next_lower
#print axioms eleven_next_domain_upper

end W20ScalarT240.Terminal17TailScalarSupport
