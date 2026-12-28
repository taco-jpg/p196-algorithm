import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra
import P196.W20ScalarT240.Terminal9FourTenProfileAlgebra

namespace W20ScalarT240.Terminal5ThirteenNineCarry
open ExceptionalPrefix Terminal76Boundary Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Image (a b c d e : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row9 13 9 a b c d) 3 e.val=1 →
    row9 13 9 a b c d=[5,12,14,10,(row9 13 9 a b c d).getD 4 0]

def After (a b c d e : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row9 13 9 a b c d) 3 e.val=1 →
  Terminal9FourTenProfile.TenResult ((row9 13 9 a b c d).getD 4 0) e.val →
    a.val=1 ∧ c.val=1 ∧ e.val=0 ∧
    row8 13 9 a b c=[1,13,17,15,13,16] ∧
    row9 13 9 a b c d=[5,12,14,10,11]

noncomputable instance (a b c d e : Fin 2) : Decidable (Image a b c d e) := by
  unfold Image
  infer_instance
noncomputable instance (a b c d e : Fin 2) : Decidable (After a b c d e) := by
  unfold After Terminal9FourTenProfile.TenResult
  infer_instance

theorem image_certificate : ∀ a b c d e : Fin 2, Image a b c d e := by decide +kernel
theorem after_certificate : ∀ a b c d e : Fin 2, After a b c d e := by decide +kernel

#print axioms image_certificate
#print axioms after_certificate
end W20ScalarT240.Terminal5ThirteenNineCarry
