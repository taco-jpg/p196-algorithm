import P196.W20ScalarT240.Terminal73ThirteenSelectedClosedAlgebra

namespace W20ScalarT240.Terminal73ThirteenFourFiveClosed
open Terminal73ThirteenSelectedClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem four_head : ∀ a b c d e : Fin 2,
    (row78 (4 : Fin 19) a b c d e).getD 0 0=8 := by
  decide +kernel

theorem five_head : ∀ a b c d e : Fin 2,
    (row78 (5 : Fin 19) a b c d e).getD 0 0=8 := by
  decide +kernel

theorem excluded (w : Fin 19) (a b c d e : Fin 2)
    (small : w.val=4 ∨ w.val=5)
    (head : (row78 w a b c d e).getD 0 0=7) : False := by
  rcases small with hw | hw
  · have equal : w=(4 : Fin 19) := Fin.ext hw
    subst w
    have wrong:=four_head a b c d e
    omega
  · have equal : w=(5 : Fin 19) := Fin.ext hw
    subst w
    have wrong:=five_head a b c d e
    omega

#print axioms four_head
#print axioms five_head
#print axioms excluded
end W20ScalarT240.Terminal73ThirteenFourFiveClosed
