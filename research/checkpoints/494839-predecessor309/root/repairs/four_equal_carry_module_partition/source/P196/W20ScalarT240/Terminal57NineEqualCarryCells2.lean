import P196.W20ScalarT240.Terminal57NineEqualCarryData
namespace W20ScalarT240.Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
private theorem cells_2000 : ∀ d e f g h : Fin 2, Gate 2 0 0 0 d e f g h := by
  decide +kernel
private theorem cells_2001 : ∀ d e f g h : Fin 2, Gate 2 0 0 1 d e f g h := by
  decide +kernel
private theorem cells_2010 : ∀ d e f g h : Fin 2, Gate 2 0 1 0 d e f g h := by
  decide +kernel
private theorem cells_2011 : ∀ d e f g h : Fin 2, Gate 2 0 1 1 d e f g h := by
  decide +kernel
private theorem cells_2100 : ∀ d e f g h : Fin 2, Gate 2 1 0 0 d e f g h := by
  decide +kernel
private theorem cells_2101 : ∀ d e f g h : Fin 2, Gate 2 1 0 1 d e f g h := by
  decide +kernel
private theorem cells_2110 : ∀ d e f g h : Fin 2, Gate 2 1 1 0 d e f g h := by
  decide +kernel
private theorem cells_2111 : ∀ d e f g h : Fin 2, Gate 2 1 1 1 d e f g h := by
  decide +kernel
theorem mode_2 (a b c d e f g h : Fin 2) : Gate 2 a b c d e f g h := by
  rcases cases2 a with rfl | rfl
  all_goals rcases cases2 b with rfl | rfl
  all_goals rcases cases2 c with rfl | rfl
  all_goals first
    | exact cells_2000 d e f g h
    | exact cells_2001 d e f g h
    | exact cells_2010 d e f g h
    | exact cells_2011 d e f g h
    | exact cells_2100 d e f g h
    | exact cells_2101 d e f g h
    | exact cells_2110 d e f g h
    | exact cells_2111 d e f g h
#print axioms mode_2
end W20ScalarT240.Terminal57NineEqualCarryReturn
