import P196.W20ScalarT240.Terminal57NineEqualCarryData
namespace W20ScalarT240.Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
private theorem cells_0000 : ∀ d e f g h : Fin 2, Gate 0 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_0001 : ∀ d e f g h : Fin 2, Gate 0 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_0010 : ∀ d e f g h : Fin 2, Gate 0 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_0011 : ∀ d e f g h : Fin 2, Gate 0 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_0100 : ∀ d e f g h : Fin 2, Gate 0 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_0101 : ∀ d e f g h : Fin 2, Gate 0 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_0110 : ∀ d e f g h : Fin 2, Gate 0 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_0111 : ∀ d e f g h : Fin 2, Gate 0 1 1 1 d e f g h := by
  decide +kernel
theorem mode_0 (a b c d e f g h : Fin 2) : Gate 0 a b c d e f g h := by
  rcases cases2 a with rfl | rfl
  all_goals rcases cases2 b with rfl | rfl
  all_goals rcases cases2 c with rfl | rfl
  all_goals first
    | exact cells_0000 d e f g h
    | exact cells_0001 d e f g h
    | exact cells_0010 d e f g h
    | exact cells_0011 d e f g h
    | exact cells_0100 d e f g h
    | exact cells_0101 d e f g h
    | exact cells_0110 d e f g h
    | exact cells_0111 d e f g h
#print axioms mode_0
end W20ScalarT240.Terminal57NineEqualCarryReturn
