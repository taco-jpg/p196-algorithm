import P196.W20ScalarT240.Terminal61SixFourFourthAlgebra

namespace W20ScalarT240.Terminal61SixFourSevenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,6,4,7,x.val] a.val).take 5
def row63 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5

/-- This is a structural projection of the accepted fourth-column profile. -/
theorem profile_seven_ports
    (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r=7) : a=1 ∧ c=1 := by
  rcases p with p | p | p | p | p | p
  all_goals
    have ports := p.1
    have cut := p.2.1
    rcases ports with ⟨hr0,ha0⟩ | ⟨hr0,ha0⟩ <;> omega

private def Gate (x : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val+a.val)/10=1 → ((row63 x a b).getD 4 0+c.val)/10=1 → 11≤x.val

private noncomputable instance (x : Fin 19) (a b c : Fin 2) :
    Decidable (Gate x a b c) := by
  unfold Gate
  infer_instance

/-- Only the new 19*2^3 two-edge implication is decided here. -/
private theorem checked : ∀ x : Fin 19, ∀ a b c : Fin 2, Gate x a b c := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c : Fin 2)
    (first : (x.val+a.val)/10=1)
    (last : ((row63 x a b).getD 4 0+c.val)/10=1) : 11≤x.val :=
  checked x a b c first last

#print axioms profile_seven_ports
#print axioms certificate
end W20ScalarT240.Terminal61SixFourSevenFifth
