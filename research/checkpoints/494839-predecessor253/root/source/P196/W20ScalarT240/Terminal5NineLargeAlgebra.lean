import P196.W20ScalarT240.Terminal0SixTenFourAlgebra

namespace W20ScalarT240.Terminal5NineLarge
open ExceptionalPrefix Terminal76Boundary Terminal0SixTenFour
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row10 (n : Nat) (a b c d e : Fin 2) : List Nat :=
  (step 9 (row9 n a b c d) e.val).take 2
def row11 (n : Nat) (a b c d e f : Fin 2) : List Nat :=
  (step 10 (row10 n a b c d e) f.val).take 2

def LargeResult (n : Nat) (a b c d e f : Fin 2) : Prop :=
    ((row11 n a b c d e f).getD 1 0≤18) ∧
    (headDigit (row11 n a b c d e f)=1 →
      row11 n a b c d e f=[1,(row11 n a b c d e f).getD 1 0]) ∧
    (headDigit (row6 n a)=15 → headDigit (row9 n a b c d)=5 →
      headDigit (row10 n a b c d e)=11 →
      headDigit (row11 n a b c d e f)=1 →
      (row10 n a b c d e).getD 1 0≠9 →
      ((row11 n a b c d e f).getD 1 0=2 ∨
       (row11 n a b c d e f).getD 1 0=7) → n=16 ∨ n=18)

instance (n : Nat) (a b c d e f : Fin 2) : Decidable (LargeResult n a b c d e f) := by
  unfold LargeResult
  infer_instance

theorem large_certificate : ∀ n : Fin 19, 11≤n.val →
    ∀ a b c d e f : Fin 2, LargeResult n.val a b c d e f := by decide

theorem row10_pair : ∀ n : Fin 19, ∀ a b c d e : Fin 2,
    headDigit (row10 n.val a b c d e)=11 →
    row10 n.val a b c d e=[11,(row10 n.val a b c d e).getD 1 0] := by decide

#print axioms large_certificate
#print axioms row10_pair
end W20ScalarT240.Terminal5NineLarge
