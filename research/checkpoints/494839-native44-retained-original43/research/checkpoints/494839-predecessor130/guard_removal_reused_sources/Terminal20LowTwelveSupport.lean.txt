import Std

namespace W20ScalarT240.Terminal20LowTwelveSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem phase20_twelve_sources : ∀ z : Fin 17, ∀ c : Fin 2,
    (z.val+1)%10+(15+(z.val+c.val)/10)%10=12 →
    z.val=6 ∨ z.val=15 := by decide +kernel

theorem phase18_twelve_seventeen_sources : ∀ z : Fin 19, ∀ c : Fin 2, ∀ T : Fin 19,
    (T.val=12 ∨ T.val=17) →
    z.val%10+(7+(z.val+c.val)/10)%10=T.val →
    (T.val=12 ∧ ((z.val=5 ∧ (z.val+c.val)/10=0) ∨
      (z.val=14 ∧ (z.val+c.val)/10=1))) ∨
    (T.val=17 ∧ z.val=9 ∧ c.val=1 ∧ (z.val+c.val)/10=1) := by decide +kernel

theorem phase17_high_five_fourteen_nine_sources : ∀ z : Fin 19, ∀ c : Fin 2, ∀ T : Fin 19,
    (T.val=5 ∨ T.val=14 ∨ T.val=9) → (z.val+c.val)/10=1 →
    (z.val+1)%10+(z.val+c.val)%10=T.val →
    (T.val=5 ∧ z.val=12 ∧ c.val=0) ∨
    (T.val=14 ∧ z.val=16 ∧ c.val=1) ∨
    (T.val=9 ∧ z.val=14 ∧ c.val=0) := by decide +kernel

theorem phase17_low_five_fourteen_nine_sources : ∀ z : Fin 19, ∀ c : Fin 2, ∀ T : Fin 19,
    (T.val=5 ∨ T.val=14 ∨ T.val=9) → (z.val+c.val)/10=0 →
    (z.val+1)%10+(z.val+c.val)%10=T.val →
    (T.val=5 ∧ z.val=2 ∧ c.val=0) ∨
    (T.val=14 ∧ z.val=6 ∧ c.val=1) ∨
    (T.val=9 ∧ (z.val=4 ∨ z.val=9) ∧ c.val=0) := by decide +kernel

#print axioms phase20_twelve_sources
#print axioms phase18_twelve_seventeen_sources
#print axioms phase17_high_five_fourteen_nine_sources
#print axioms phase17_low_five_fourteen_nine_sources
end W20ScalarT240.Terminal20LowTwelveSupport
