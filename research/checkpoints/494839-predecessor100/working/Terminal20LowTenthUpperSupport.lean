import Std

namespace W20ScalarT240.Terminal20LowTenthUpperSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem phase18_after_seven_upper : ∀ z : Fin 19, ∀ c : Fin 2,
    z.val%10+(7+(z.val+c.val)/10)%10≤17 := by decide +kernel

theorem phase19_high_seventeen_upper : ∀ z : Fin 18, ∀ c : Fin 2,
    (z.val+c.val)/10=1 →
    (z.val+1)%10+(z.val+c.val)%10≤16 := by decide +kernel

theorem phase20_after_fifteen_upper : ∀ z : Fin 17, ∀ c : Fin 2,
    (z.val+1)%10+(15+(z.val+c.val)/10)%10≤14 := by decide +kernel

theorem phase20_fourteen_source_eight : ∀ z : Fin 17, ∀ c : Fin 2,
    (z.val+1)%10+(15+(z.val+c.val)/10)%10=14 → z.val=8 := by decide +kernel

theorem phase19_eight_source_thirteen : ∀ z : Fin 18, ∀ c : Fin 2,
    (z.val+c.val)/10=1 →
    (z.val+1)%10+(z.val+c.val)%10=8 → z.val=13 ∧ c.val=1 := by decide +kernel

theorem phase18_thirteen_sources : ∀ z : Fin 19, ∀ c : Fin 2,
    z.val%10+(7+(z.val+c.val)/10)%10=13 →
    (z.val=6 ∧ (z.val+c.val)/10=0) ∨ (z.val=15 ∧ (z.val+c.val)/10=1) := by decide +kernel

theorem phase17_high_six_fifteen_sources : ∀ z : Fin 19, ∀ c : Fin 2, ∀ T : Fin 19,
    (T.val=6 ∨ T.val=15) → (z.val+c.val)/10=1 →
    (z.val+1)%10+(z.val+c.val)%10=T.val →
    (T.val=6 ∧ z.val=12 ∧ c.val=1) ∨ (T.val=15 ∧ z.val=17 ∧ c.val=0) := by decide +kernel

theorem phase17_low_six_fifteen_sources : ∀ z : Fin 19, ∀ c : Fin 2, ∀ T : Fin 19,
    (T.val=6 ∨ T.val=15) → (z.val+c.val)/10=0 →
    (z.val+1)%10+(z.val+c.val)%10=T.val →
    (T.val=6 ∧ z.val=2 ∧ c.val=1) ∨ (T.val=15 ∧ z.val=7 ∧ c.val=0) := by decide +kernel

#print axioms phase18_after_seven_upper
#print axioms phase19_high_seventeen_upper
#print axioms phase20_after_fifteen_upper
#print axioms phase20_fourteen_source_eight
#print axioms phase19_eight_source_thirteen
#print axioms phase18_thirteen_sources
#print axioms phase17_high_six_fifteen_sources
#print axioms phase17_low_six_fifteen_sources
end W20ScalarT240.Terminal20LowTenthUpperSupport
