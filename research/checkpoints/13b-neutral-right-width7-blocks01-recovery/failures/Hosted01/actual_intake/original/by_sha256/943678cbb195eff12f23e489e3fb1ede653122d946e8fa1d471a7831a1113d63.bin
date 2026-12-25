import Std
namespace NeutralNineCap
set_option maxHeartbeats 1000000
theorem nine_carry (c : Nat) (hc : c ≤ 1) : (9+c)/10=c := by omega

theorem nine_digit (c : Nat) (hc : c ≤ 1) : (9+c)%10=9*(1-c) := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> decide

private theorem shifted_table : ∀ (x : Fin 19) (c b : Fin 2),
    c.val+(x.val+b.val)/10=1 →
    (((x.val+c.val)%10+9*c.val=9 ↔ x.val=9) ∧
    ((x.val+c.val)%10+(x.val+b.val)%10=9 ↔
      x.val=9 ∨ (x.val=4 ∧ b.val=0) ∨ (x.val=14 ∧ b.val=1))) := by decide

/-- The exact arithmetic of the first cap cell after a neutral collar. -/
theorem shifted_head_iff (x c b : Nat) (hx : x≤18) (hc : c≤1) (hb : b≤1)
    (hopp : c+(x+b)/10=1) :
    ((x+c)%10+9*c=9 ↔ x=9) ∧
    ((x+c)%10+(x+b)%10=9 ↔ x=9 ∨ (x=4 ∧ b=0) ∨ (x=14 ∧ b=1)) := by
  exact shifted_table ⟨x,by omega⟩ ⟨c,by omega⟩ ⟨b,by omega⟩ hopp



#print axioms shifted_head_iff
end NeutralNineCap
