import P196.W20ScalarT240.Terminal29SevenHigh33Algebra

namespace W20ScalarT240.Terminal13CommonFourteenReturn
open Terminal29SevenHigh33
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Selection (x a b : Nat) (q30 q31 : List Nat) : Prop :=
  (x=9 ∧ a=1 ∧ b=1 ∧
    q30=[15,4,5,9,18,10,16,9] ∧ q31=[8,10,9,15,8,10,8,7]) ∨
  (x=10 ∧ a=0 ∧
    q30=[15,4,5,9,18,10,16,0] ∧ q31=[8,10,9,15,8,10,8,7]) ∨
  (x=14 ∧ a=1 ∧ b=1 ∧
    q30=[15,4,5,9,18,10,16,9] ∧ q31=[8,10,9,15,8,10,8,7])

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x a b : Nat) (q30 q31 : List Nat) :
    Decidable (Selection x a b q30 q31) := by
  unfold Selection
  infer_instance

private def Gate (x : Fin 19) (a b : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  (row31 x a b).getD 7 0=7 →
  Selection x.val a.val b.val (row30 x a) (row31 x a b)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x : Fin 19) (a b : Fin 2) :
    Decidable (Gate x a b) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ (x : Fin 19) (a b : Fin 2), Gate x a b := by
  decide +kernel

theorem certificate (x : Fin 19) (a b : Fin 2)
    (gate29 : (x.val+a.val)/10=1)
    (value31 : (row31 x a b).getD 7 0=7) :
    Selection x.val a.val b.val (row30 x a) (row31 x a b) :=
  checked x a b gate29 value31

#print axioms certificate
end W20ScalarT240.Terminal13CommonFourteenReturn
