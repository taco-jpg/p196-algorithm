import Std

namespace W20ScalarT240.Terminal16LowTenthSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem moving_four_thirteen_to_thirteen : ∀ s z : Fin 19, ∀ c L : Fin 2,
    (s.val=4 ∨ s.val=13) →
    (z.val+(s.val+L.val)/10)%10+(s.val+(z.val+c.val)/10)%10=13 →
    (s.val=4 ∧ z.val=9 ∧ c.val=0 ∧ (z.val+(s.val+L.val)/10)/10=0) ∨
      z.val=18 := by decide +kernel

theorem moving_eighteen_to_thirteen : ∀ z : Fin 19, ∀ c L : Fin 2,
    (z.val+(18+L.val)/10)%10+(18+(z.val+c.val)/10)%10=13 →
    z.val=4 ∨ z.val=13 := by decide +kernel

theorem moving_nine_zero_to_thirteen : ∀ z : Fin 19, ∀ c : Fin 2,
    (z.val+c.val)/10=0 →
    z.val%10+(9+(z.val+c.val)/10)%10=13 → z.val=4 := by decide +kernel

#print axioms moving_four_thirteen_to_thirteen
#print axioms moving_eighteen_to_thirteen
#print axioms moving_nine_zero_to_thirteen
end W20ScalarT240.Terminal16LowTenthSupport
