import P196.W20ScalarT240.Terminal57NineEqualCarryData
namespace W20ScalarT240.Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
private theorem cells_1000 : ∀ d e f g h : Fin 2, Gate 1 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_1001 : ∀ d e f g h : Fin 2, Gate 1 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_1010 : ∀ d e f g h : Fin 2, Gate 1 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_1011 : ∀ d e f g h : Fin 2, Gate 1 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_1100 : ∀ d e f g h : Fin 2, Gate 1 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_1101 : ∀ d e f g h : Fin 2, Gate 1 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_1110 : ∀ d e f g h : Fin 2, Gate 1 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_1111 : ∀ d e f g h : Fin 2, Gate 1 1 1 1 d e f g h := by
  decide +kernel
theorem mode_1 (a b c d e f g h : Fin 2) : Gate 1 a b c d e f g h := by
  rcases cases2 a with rfl | rfl
  all_goals rcases cases2 b with rfl | rfl
  all_goals rcases cases2 c with rfl | rfl
  all_goals first
    | exact cells_1000 d e f g h
    | exact cells_1001 d e f g h
    | exact cells_1010 d e f g h
    | exact cells_1011 d e f g h
    | exact cells_1100 d e f g h
    | exact cells_1101 d e f g h
    | exact cells_1110 d e f g h
    | exact cells_1111 d e f g h
#print axioms mode_1
end W20ScalarT240.Terminal57NineEqualCarryReturn
