import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal61EightHighDeadFifths
open Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem thirteen : ∀ a b c d : Fin 2,
    (row65 16 13 a b c d).getD 2 0=9 := by
  decide +kernel

private theorem seventeen : ∀ a b c d : Fin 2,
    (row65 16 17 a b c d).getD 2 0=9 := by
  decide +kernel

private theorem eighteen : ∀ a b c d : Fin 2,
    (row65 16 18 a b c d).getD 2 0=9 := by
  decide +kernel

theorem third_nine (x : Fin 19) (a b c d : Fin 2)
    (hx : x.val∈[13,17,18]) :
    (row65 16 x a b c d).getD 2 0=9 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with hx | hx | hx
  · have eqx : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact thirteen a b c d
  · have eqx : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact seventeen a b c d
  · have eqx : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact eighteen a b c d

#print axioms third_nine
end W20ScalarT240.Terminal61EightHighDeadFifths
