import P196.W20ScalarT240.Terminal17ElevenHighFifthAlgebra

namespace W20ScalarT240.Terminal17ElevenThree
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem profile_twenty_of_zero (b c d : Nat) (q18 q19 q20 q21 : List Nat)
    (p : Terminal17ElevenHighFifth.Profile 11 0 b c d 0 q18 q19 q20 q21) :
    q20=[12,15,9,3,13] := by
  rcases p.2.2.2 with s | s | s | s | s
  · rcases s.1 with s | s
    · exact False.elim ((by decide : (11 : Nat)≠10) s.1)
    · exact False.elim ((by decide : (11 : Nat)≠14) s.1)
  · rcases s.1 with s | s
    · exact False.elim ((by decide : (11 : Nat)≠10) s.1)
    · exact False.elim ((by decide : (11 : Nat)≠15) s.1)
  · exact s.2.2.2.1
  · exact False.elim (Nat.zero_ne_one s.2.2.1)
  · rcases s.1 with s | s
    · exact False.elim (Nat.zero_ne_one s.2.1)
    · exact False.elim ((by decide : (11 : Nat)≠16) s.1)

def row21 (z : Fin 19) (d : Fin 2) : List Nat :=
  (step 20 [12,15,9,3,13,z.val] d.val).take 5

theorem certificate : ∀ z : Fin 19, ∀ d : Fin 2,
    (row21 z d).getD 4 0=3 → z.val=9 ∧ d.val=0 := by
  decide +kernel

#print axioms profile_twenty_of_zero
#print axioms certificate
end W20ScalarT240.Terminal17ElevenThree
