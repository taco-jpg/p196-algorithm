import Std

namespace W20ScalarT240.Terminal18HighNinthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem low_one_high_zero_to_seventeen : ∀ z : Fin 19, ∀ c : Fin 2,
    ((z : Nat)+c)/10=0 →
    ((z : Nat)+1)%10+((z : Nat)+c)%10=17 →
    (z : Nat)=8 ∧ (c : Nat)=0 := by decide +kernel

theorem low_zero_high_zero_to_nine : ∀ z : Fin 19, ∀ c : Fin 2,
    ((z : Nat)+c)/10=0 →
    ((z : Nat)+0)%10+((z : Nat)+c)%10=9 →
    (z : Nat)=4 ∧ (c : Nat)=1 := by decide +kernel

theorem low_zero_high_one_to_eight : ∀ z : Fin 19, ∀ c : Fin 2,
    ((z : Nat)+c)/10=1 →
    ((z : Nat)+0)%10+((z : Nat)+c)%10=8 →
    (z : Nat)=14 ∧ (c : Nat)=0 := by decide +kernel

theorem low_zero_high_one_to_fifteen : ∀ z : Fin 19, ∀ c : Fin 2,
    ((z : Nat)+c)/10=1 →
    ((z : Nat)+0)%10+((z : Nat)+c)%10=15 →
    (z : Nat)=17 ∧ (c : Nat)=1 := by decide +kernel

theorem moving_seven_sixteen_to_eight : ∀ s z : Fin 19, ∀ c : Fin 2,
    ((s : Nat)=7 ∨ (s : Nat)=16) →
    ((z : Nat)+(s : Nat)/10)%10+((s : Nat)+((z : Nat)+c)/10)%10=8 →
    (z : Nat)=1 ∨ (z : Nat)=10 := by decide +kernel

theorem moving_one_ten_to_four : ∀ s z : Fin 19, ∀ c : Fin 2,
    ((s : Nat)=1 ∨ (s : Nat)=10) →
    ((z : Nat)+(s : Nat)/10)%10+((s : Nat)+((z : Nat)+c)/10)%10=4 →
    (z : Nat)=3 ∨ (z : Nat)=12 := by decide +kernel

theorem three_twelve_output_upper (s z c L : Nat)
    (hs : s=3 ∨ s=12) (hz : z≤18) (hc : c≤1) :
    (z+L)%10+(s+(z+c)/10)%10≤13 := by
  have hmod : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;> simp [bit] <;> omega

#print axioms low_one_high_zero_to_seventeen
#print axioms low_zero_high_zero_to_nine
#print axioms low_zero_high_one_to_eight
#print axioms low_zero_high_one_to_fifteen
#print axioms moving_seven_sixteen_to_eight
#print axioms moving_one_ten_to_four
#print axioms three_twelve_output_upper
end W20ScalarT240.Terminal18HighNinthSupport
