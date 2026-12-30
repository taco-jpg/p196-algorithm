import P196.W20ScalarT240.Terminal61SixFourFourthAlgebra

namespace W20ScalarT240.Terminal61SixFourEightFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row63 (i : Fin 2) (b : Fin 2) : List Nat :=
  (step 62 [15,12,8,16,9+i.val] b.val).take 5

theorem cut61_zero : ∀ i : Fin 2, (4+i.val+(1-i.val))/10=0 := by
  decide +kernel

theorem row62_fixed : ∀ i : Fin 2,
    (step 61 [7,6,4,8,4+i.val] (1-i.val)).take 5=
      [15,12,8,16,9+i.val] := by
  decide +kernel

theorem row63_cut_zero : ∀ i b c : Fin 2,
    ((row63 i b).getD 4 0+c.val)/10=0 := by
  decide +kernel

/-- A structural projection of the accepted six-arm profile. -/
theorem profile_eight_zero_cut63_one
    (r a c h : Nat) (q62 q63 q64 q65 : List Nat)
    (p : Terminal61SixFourFourth.Profile r a c h q62 q63 q64 q65)
    (hr : r=8) (ha : a=0) : c=1 := by
  rcases p with p | p | p | p | p | p
  all_goals
    have ports := p.1
    have cut := p.2.1
    rcases ports with ⟨hr0,ha0⟩ | ⟨hr0,ha0⟩ <;> omega

#print axioms cut61_zero
#print axioms row62_fixed
#print axioms row63_cut_zero
#print axioms profile_eight_zero_cut63_one
end W20ScalarT240.Terminal61SixFourEightFifth
