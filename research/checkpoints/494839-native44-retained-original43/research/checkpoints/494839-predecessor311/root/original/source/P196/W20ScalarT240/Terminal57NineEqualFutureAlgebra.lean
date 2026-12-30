import P196.W20ScalarT240.Terminal57NineEqualFutureCells0
import P196.W20ScalarT240.Terminal57NineEqualFutureCells1
import P196.W20ScalarT240.Terminal57NineEqualFutureCells2
import P196.W20ScalarT240.Terminal57NineEqualFutureCells3
import P196.W20ScalarT240.Terminal57NineEqualFutureCells4
namespace W20ScalarT240.Terminal57NineEqualFuture
set_option autoImplicit false
set_option Elab.async false
theorem certificate (i : Fin 5) (a b c d e f g h : Fin 2) : Gate i a b c d e f g h := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
    have values : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 := by omega
    rcases values with h | h | h | h | h
    all_goals simp_all [Fin.ext_iff]
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact mode_0 a b c d e f g h
  · exact mode_1 a b c d e f g h
  · exact mode_2 a b c d e f g h
  · exact mode_3 a b c d e f g h
  · exact mode_4 a b c d e f g h
#print axioms certificate
end W20ScalarT240.Terminal57NineEqualFuture
