import P196.W20ScalarT240.Terminal17TwoFutureAlgebra

/-! Only the short phase17/18 image is selected here. The established
TripleProfile and all later actual future theorems are reused unchanged. -/
namespace W20ScalarT240.Terminal17Backward
open Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def TwoThirdProfile (r a : Nat) : Prop :=
  ((r=14 ∨ r=16) ∧ a=0) ∨ ((r=11 ∨ r=18) ∧ a=1)

def SevenThirdProfile (r a : Nat) : Prop :=
  ((r=4 ∨ r=6) ∧ a=0) ∨ ((r=1 ∨ r=8) ∧ a=1)

def RefinedTriple (k r a : Nat) : Prop :=
  (k=2 ∧ TwoThirdProfile r a) ∨ (k=7 ∧ SevenThirdProfile r a)

private instance (k r a : Nat) : Decidable (TripleProfile k r a) := by
  unfold TripleProfile SevenProfile
  infer_instance

private instance (r a : Nat) : Decidable (TwoThirdProfile r a) := by
  unfold TwoThirdProfile
  infer_instance

theorem two_selected : ∀ r : Fin 19, ∀ a b : Fin 2,
    TripleProfile 2 r.val a.val →
    (row19 2 r a b=[6,7,9] ∨ row19 2 r a b=[6,7,14]) →
    TwoThirdProfile r.val a.val := by
  decide +kernel

#print axioms two_selected
end W20ScalarT240.Terminal17Backward
