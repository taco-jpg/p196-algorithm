import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Future heads16/17 fix three actual inlets after phase11 [1,2,10]. -/
namespace W20ScalarT240.Terminal11TenFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem step11_ten (g : Nat) (hg : g≤1) : step 11 [1,2,10] g=[3,5,g] := by
  rcases bit_cases g hg with rfl | rfl <;> rfl
theorem step12_five (g a : Nat) (hg : g≤1) (ha : a≤1) :
    step 12 [3,5,g] a=[8,5+g] := by
  rcases bit_cases g hg with rfl | rfl <;> rcases bit_cases a ha with rfl | rfl <;> rfl
theorem step13_five (g b : Nat) (hg : g≤1) (hb : b≤1) :
    step 13 [8,5+g] b=[17,10+2*g+b] := by
  rcases bit_cases g hg with rfl | rfl <;> rcases bit_cases b hb with rfl | rfl <;> rfl
theorem step14_ten (g b c : Nat) (hg : g≤1) (hb : b≤1) (hc : c≤1) :
    step 14 [17,10+2*g+b] c=[8,9+2*g+b] := by
  rcases bit_cases g hg with rfl | rfl <;> rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> rfl

theorem future_gate : ∀ g b d e : Fin 2,
    headDigit ((step 15 [8,9+2*g.val+b.val] d.val).take 2)=17 →
    headDigit ((step 16 ((step 15 [8,9+2*g.val+b.val] d.val).take 2) e.val).take 1)=10 →
    g.val=1 ∧ b.val=0 ∧ d.val=0 := by decide

theorem step15_selected : step 15 [8,11] 0=[17,2] := by rfl
#print axioms step11_ten
#print axioms step12_five
#print axioms step13_five
#print axioms step14_ten
#print axioms future_gate
#print axioms step15_selected
end W20ScalarT240.Terminal11TenFuture
