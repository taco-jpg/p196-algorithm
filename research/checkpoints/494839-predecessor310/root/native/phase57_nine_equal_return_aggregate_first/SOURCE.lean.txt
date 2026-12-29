import P196.W20ScalarT240.Terminal57NineEqualCarryCells0
import P196.W20ScalarT240.Terminal57NineEqualCarryCells1
import P196.W20ScalarT240.Terminal57NineEqualCarryCells2
import P196.W20ScalarT240.Terminal57NineEqualCarryCells3

namespace W20ScalarT240.Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
theorem certificate (i : Fin 4) (a b c d e f g h : Fin 2)
    (later : Terminal65ThirdCarryPorts.Selection ((row65 i a b c d e f g).getD 1 0)
      ((row65 i a b c d e f g).getD 2 0) (cut65 (row65 i a b c d e f g) h)) : False := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases hv with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hi with rfl | rfl | rfl | rfl
  · exact mode_0 a b c d e f g h later
  · exact mode_1 a b c d e f g h later
  · exact mode_2 a b c d e f g h later
  · exact mode_3 a b c d e f g h later

#print axioms certificate
end W20ScalarT240.Terminal57NineEqualCarryReturn
