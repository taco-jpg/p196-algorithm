import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5TenMiddle
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (n : Nat) (a : Fin 2) : List Nat := (step 5 [7,10,n] a.val).take 3
def row7 (n : Nat) (a b : Fin 2) : List Nat := (step 6 (row6 n a) b.val).take 3
def row8 (n : Nat) (a b c : Fin 2) : List Nat := (step 7 (row7 n a b) c.val).take 3
def row9 (n : Nat) (a b c d : Fin 2) : List Nat := (step 8 (row8 n a b c) d.val).take 2
def row10 (n : Nat) (a b c d e : Fin 2) : List Nat :=
  (step 9 (row9 n a b c d) e.val).take 2
def row11 (n : Nat) (a b c d e f : Fin 2) : List Nat :=
  (step 10 (row10 n a b c d e) f.val).take 2

def MiddleProfile (n : Nat) (a b c d e f : Fin 2) : Prop :=
  (n=3 ∨ n=6 ∨ n=8) ∧ a.val=(if n=3 then 1 else 0) ∧
  c.val=(if n=6 then 0 else 1) ∧ e.val=1 ∧
  row8 n a b c=[1,13,if n=6 then 8 else 17] ∧
  row9 n a b c d=[5,12] ∧ row10 n a b c d e=[11,5] ∧
  row11 n a b c d e f=[1,7]

instance (n : Nat) (a b c d e f : Fin 2) : Decidable (MiddleProfile n a b c d e f) := by
  unfold MiddleProfile
  infer_instance

def MiddleResult (n : Nat) (a b c d e f : Fin 2) : Prop :=
  (row11 n a b c d e f).getD 1 0≤18 ∧
  (headDigit (row11 n a b c d e f)=1 →
    row11 n a b c d e f=[1,(row11 n a b c d e f).getD 1 0]) ∧
  (headDigit (row6 n a)=15 → headDigit (row9 n a b c d)=5 →
    headDigit (row10 n a b c d e)=11 → headDigit (row11 n a b c d e f)=1 →
    (row11 n a b c d e f).getD 1 0=7 → MiddleProfile n a b c d e f)

instance (n : Nat) (a b c d e f : Fin 2) : Decidable (MiddleResult n a b c d e f) := by
  unfold MiddleResult
  infer_instance

theorem middle_certificate : ∀ n : Fin 9,
    (n.val=3 ∨ n.val=5 ∨ n.val=6 ∨ n.val=7 ∨ n.val=8) →
    ∀ a b c d e f : Fin 2, MiddleResult n.val a b c d e f := by decide

#print axioms middle_certificate
end W20ScalarT240.Terminal5TenMiddle
