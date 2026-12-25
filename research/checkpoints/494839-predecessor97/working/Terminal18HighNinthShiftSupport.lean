import Std
namespace W20ScalarT240.Terminal18HighNinthShiftSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem phase18_previous_nine_to_seventeen : ∀ z : Fin 19, ∀ c : Fin 2,
    ((z : Nat)+c)/10=0 →
    ((z : Nat)+1)%10+(9+((z : Nat)+c)/10)%10=17 →
    (z : Nat)=7 := by decide +kernel

theorem phase17_high_to_seven : ∀ z : Fin 19, ∀ c : Fin 2,
    ((z : Nat)+c)/10=1 →
    ((z : Nat)+0)%10+((z : Nat)+c)%10=7 →
    (z : Nat)=13 ∧ (c : Nat)=1 := by decide +kernel

theorem moving_three_twelve_to_thirteen : ∀ s z : Fin 19, ∀ c L : Fin 2,
    ((s : Nat)=3 ∨ (s : Nat)=12) →
    ((z : Nat)+((s : Nat)+L)/10)%10+
      ((s : Nat)+((z : Nat)+c)/10)%10=13 →
    (s : Nat)=3 ∧ (z : Nat)=9 ∧ (c : Nat)=1 ∧
    ((s : Nat)+L)/10=0 ∧ ((z : Nat)+c)/10=1 := by decide +kernel

#print axioms phase18_previous_nine_to_seventeen
#print axioms phase17_high_to_seven
#print axioms moving_three_twelve_to_thirteen
end W20ScalarT240.Terminal18HighNinthShiftSupport
