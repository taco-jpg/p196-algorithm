import P196.W20ScalarT240.Terminal49HighWidthEightAlgebra
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal49HighWidthNine
open Terminal49HighWidthEight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source49 (base : Nat) (x y : Fin 19) : List Nat :=
  [10,3,9,13,9,x.val,y.val,scalar (base+49)]
def row54 (base : Nat) (x y : Fin 19) : List Nat :=
  physicalNext 8 (base+53) (row53 8 base (source49 base x y))

/-- Global scalar-tail facts are reused as premises on the SAME rows.
Only the new physical width8 case is enumerated. -/
private def Gate (b : Fin 3) (x y : Fin 19) : Prop :=
  pathB 8 (80*b.val) (source49 (80*b.val) x y)=true →
  edgeB 8 (80*b.val+53)
    (row53 8 (80*b.val) (source49 (80*b.val) x y))
    (row54 (80*b.val) x y)=true →
  tailDigit 8 (row53 8 (80*b.val) (source49 (80*b.val) x y))=scalar (80*b.val+53) →
  tailDigit 8 (row54 (80*b.val) x y)=scalar (80*b.val+54) →
  False

private instance (b : Fin 3) (x y : Fin 19) : Decidable (Gate b x y) := by
  unfold Gate
  infer_instance

theorem width_eight : ∀ b : Fin 3, ∀ x y : Fin 19, Gate b x y := by
  decide +kernel

#print axioms width_eight
end W20ScalarT240.Terminal49HighWidthNine
