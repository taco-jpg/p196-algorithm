import Std

namespace W20ScalarT240.Terminal16LowNinthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem moving_three_twelve_to_eight : ∀ s z : Fin 19, ∀ c : Fin 2,
    (s.val=3 ∨ s.val=12) →
    (z.val+s.val/10)%10+(s.val+(z.val+c.val)/10)%10=8 →
    z.val=5 ∨ z.val=14 := by decide +kernel

theorem moving_five_fourteen_to_nine : ∀ s z : Fin 19, ∀ c : Fin 2,
    (s.val=5 ∨ s.val=14) →
    (z.val+s.val/10)%10+(s.val+(z.val+c.val)/10)%10=9 →
    z.val=4 ∨ z.val=13 := by decide +kernel

theorem moving_five_fourteen_to_fourteen : ∀ s z : Fin 19, ∀ c : Fin 2,
    (s.val=5 ∨ s.val=14) →
    (z.val+s.val/10)%10+(s.val+(z.val+c.val)/10)%10=14 →
    (z.val=9 ∧ c.val=0 ∧ s.val=5) ∨ z.val=18 := by decide +kernel

theorem phase17_low_one_to_seven : ∀ z : Fin 19, ∀ c : Fin 2,
    (z.val+c.val)/10=1 →
    (z.val+1)%10+(z.val+c.val)%10=7 →
    z.val=13 ∧ c.val=0 := by decide +kernel

#print axioms moving_three_twelve_to_eight
#print axioms moving_five_fourteen_to_nine
#print axioms moving_five_fourteen_to_fourteen
#print axioms phase17_low_one_to_seven
end W20ScalarT240.Terminal16LowNinthSupport
