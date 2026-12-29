import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveTenSixtyFive
open Terminal76Boundary Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have h : a.val=0 ∨ a.val=1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem row62_nine :
    row62 16 9 1=[15,12,17,13,0] := by rfl

theorem row63_nine (b : Fin 2) :
    row63 16 9 1 b=[7,9,11,12,4] := by
  rcases bit_cases b with rfl | rfl <;> rfl

theorem row64_nine (b c : Fin 2) :
    row64 16 9 1 b c=[15,9,3,5,9+c.val] := by
  rw [row64,row63_nine]
  rcases bit_cases c with rfl | rfl <;> rfl

theorem row65_nine (b c d : Fin 2) :
    row65 16 9 1 b c d=
      [5,13,8,(9+c.val)%10+5+(9+c.val+d.val)/10] := by
  rw [row65,row64_nine]
  rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> rfl

theorem fourth_ports (c d k : Fin 2)
    (h : Terminal65ThirteenFourthPorts.Port 8
      ((9+c.val)%10+5+(9+c.val+d.val)/10) k.val) :
    c.val=0 ∧ d.val=0 ∧ k.val=1 := by
  have hk := k.isLt
  rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl
  all_goals
    simp only [Terminal65ThirteenFourthPorts.Port,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at h
    omega

#print axioms row65_nine
#print axioms fourth_ports
end W20ScalarT240.Terminal56SixSixteenTwelveTenSixtyFive
