import P196.W20ScalarT240.Terminal57TwoNineRangeAlgebra

namespace W20ScalarT240.Terminal57TwoFullClosed
open Terminal57TwoNineRange
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (row58 2 x a).getD 0 0=16 →
  (row61 2 x a b c d).getD 0 0=7 →
  (x.val+a.val)/10=1 ∧
  ((row59 2 x a b).getD 2 0+c.val)/10=0 ∧
  x.val∈[9,10,11,12,13,14,15,16,17]

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

/-- This new full-domain implication has 19*2^4 cells. The older restricted
range classifier is imported without restating its proof. -/
private theorem finite_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate x a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (h58 : (row58 2 x a).getD 0 0=16)
    (h61 : (row61 2 x a b c d).getD 0 0=7) :
    (x.val+a.val)/10=1 ∧
    ((row59 2 x a b).getD 2 0+c.val)/10=0 ∧
    x.val∈[9,10,11,12,13,14,15,16,17] :=
  finite_gate x a b c d h58 h61

#print axioms certificate
end W20ScalarT240.Terminal57TwoFullClosed
