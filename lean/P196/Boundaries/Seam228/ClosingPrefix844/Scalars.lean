import Init
namespace N228ClosingPrefix844.Finite
set_option Elab.async false
set_option maxHeartbeats 200000
def A (s : Fin 2) : Nat := if s.val=0 then 1 else 10
def B (s : Fin 2) : Nat := if s.val=0 then 3 else 12
theorem head_checked : ∀ a : Fin 19, ∀ e : Fin 2,
    a.val%10+(5+(a.val+e.val)/10)=6 → a.val=1 ∨ a.val=10 := by decide +kernel
theorem second_checked : ∀ s : Fin 2, ∀ b : Fin 19, ∀ e : Fin 2,
    (b.val+A s/10)%10+(A s+(b.val+e.val)/10)%10=4 →
    b.val=3 ∨ b.val=12 := by decide +kernel
theorem third_checked : ∀ s z : Fin 2, ∀ d : Fin 19, ∀ k : Fin 2,
    (d.val+(B z+A s/10)/10)%10+(B z+(d.val+k.val)/10)%10=2 →
    B z=12 ∧ d.val=9 ∧ k.val=0 ∧ (B z+A s/10)/10=1 := by decide +kernel

#print axioms head_checked
#print axioms second_checked
#print axioms third_checked
end N228ClosingPrefix844.Finite
