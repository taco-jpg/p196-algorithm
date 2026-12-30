import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact late transport for phase76 prefix120417v, keeping all omitted carries
independent. These are finite symbolic identities, not a saved graph premise. -/
namespace W20ScalarT240.Terminal76FifthOneSeven
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def returnFifth (v a : Nat) : Nat :=
  if v=2 ∧ a=0 then 8 else 9

def returnSixth (v a c : Nat) : Nat :=
  if v=2 then (if a=0 then 16 else 7+c) else 8+a

def returnRow (v a c : Nat) : List Nat :=
  [8,11,12,9,returnFifth v a,returnSixth v a c]

theorem seven_return_steps (v c76 c77 c78 : Nat)
    (hv : v=2 ∨ v=3) (h76 : c76≤1) (h77 : c77≤1) (h78 : c78≤1) :
    step 78 (step 77 (step 76 [1,2,0,4,1,7,v] c76) c77) c78 =
      returnRow v c77 c78 := by
  have b76 : c76=0 ∨ c76=1 := by omega
  have b77 : c77=0 ∨ c77=1 := by omega
  have b78 : c78=0 ∨ c78=1 := by omega
  rcases hv with rfl | rfl <;> rcases b76 with rfl | rfl <;>
    rcases b77 with rfl | rfl <;> rcases b78 with rfl | rfl <;> rfl

theorem seven_return_arithmetic (v a c z h4 h5 : Nat)
    (hv : v=2 ∨ v=3) (ha : a≤1) (hc : c≤1) (hz : z≤1)
    (e5 : h5=(returnSixth v a c+z)/10)
    (e4 : h4=(returnFifth v a+h5)/10)
    (e3 : 1=(9+h4)/10) : v=3 ∧ a=1 ∧ z=1 := by
  have ba : a=0 ∨ a=1 := by omega
  rcases hv with rfl | rfl <;> rcases ba with rfl | rfl <;>
    simp [returnFifth,returnSixth] at e4 e5 <;> omega

#print axioms seven_return_steps
#print axioms seven_return_arithmetic
end W20ScalarT240.Terminal76FifthOneSeven
