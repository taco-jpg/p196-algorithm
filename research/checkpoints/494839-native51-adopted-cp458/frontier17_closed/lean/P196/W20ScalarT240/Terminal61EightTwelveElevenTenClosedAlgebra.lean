import P196.W20ScalarT240.Terminal61EightTwelveElevenSmallAlgebra

namespace W20ScalarT240.Terminal61EightTwelveElevenTenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem two_rows : ∀ b : Fin 2,
    Terminal61EightTwelveElevenSmall.row62 10 (0 : Fin 2)=[15,17,5,4,1] ∧
    Terminal61EightTwelveElevenSmall.row63 10 (0 : Fin 2) b=[7,14,13,9,5] := by
  decide +kernel

theorem sixth63_image (t b : Nat) :
    (step 62 [15,17,5,4,1,t] b).getD 5 0=
      t%10+(1+(t+b)/10)%10 := by
  rfl

theorem sixth63_bound (t b : Nat) (ht : t≤18) (hb : b≤1) :
    t%10+(1+(t+b)/10)%10≤11 := by
  have quotient : (t+b)/10≤1 := by omega
  have reduced : (1+(t+b)/10)%10=1+(t+b)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have remainder : t%10<10 := Nat.mod_lt _ (by decide)
  rw [reduced]
  omega

theorem sixth64_image (z c : Nat) :
    (step 63 [7,14,13,9,5,z] c).getD 5 0=
      z%10+(z+c)%10 := by
  rfl

theorem fifth65_image (w d : Nat) :
    (step 64 [15,9,7,9,12,w] d).getD 4 0=
      (w+1)%10+(12+(w+d)/10)%10 := by
  rfl

theorem fifth65_bound (z c d : Nat)
    (hz : z≤11) (hc : c≤1) (hd : d≤1) (middle : (z+c)/10=1) :
    let w := z%10+(z+c)%10
    (w+1)%10+(12+(w+d)/10)%10≤6 := by
  have lower : 9≤z := by omega
  have values : z=9 ∨ z=10 ∨ z=11 := by omega
  have bits : c=0 ∨ c=1 := by omega
  dsimp only
  rcases values with rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

#print axioms two_rows
#print axioms sixth63_image
#print axioms sixth63_bound
#print axioms sixth64_image
#print axioms fifth65_image
#print axioms fifth65_bound
end W20ScalarT240.Terminal61EightTwelveElevenTenClosed
