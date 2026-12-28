import P196.W20ScalarT240.Terminal5ThreeFourthGate

/-! The fourth-eight projection reaches the newly excluded phase11 [1,2,9]. -/
namespace W20ScalarT240.Terminal5ThreeFourthGate
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eight_certificate : ∀ a b c d e f g : Fin 2,
    (row11 8 a b c d e f).take 2=[1,(row11 8 a b c d e f).getD 1 0] ∧
    (row11 8 a b c d e f).getD 1 0≤18 ∧
    (headDigit (row10 8 a b c d e)=11 →
      compatible (row11 8 a b c d e f) g → row11 8 a b c d e f=[1,2,9]) := by
  decide

#print axioms eight_certificate
end W20ScalarT240.Terminal5ThreeFourthGate
