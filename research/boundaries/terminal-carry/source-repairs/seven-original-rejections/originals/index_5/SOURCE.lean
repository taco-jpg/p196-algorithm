import P196.W20ScalarT240.Terminal65SeventeenSixteenAlgebra
import P196.W20ScalarT240.Terminal57FiveElevenFutureAlgebra

namespace W20ScalarT240.Terminal61EightTwelveFifteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,15,x.val] a.val).take 5
def row63 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

def Profile (x a c d : Nat) (q64 q65 : List Nat) : Prop :=
  ((x=12 ∧ a=1) ∨ (x=17 ∧ a=0)) ∧
  c=1 ∧ d=0 ∧ q64=[15,9,7,18,9] ∧ q65=[5,17,16,8]

private instance (x a c d : Nat) (q64 q65 : List Nat) :
    Decidable (Profile x a c d q64 q65) := by
  unfold Profile
  infer_instance

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row63 x a b).getD 4 0+c.val)/10=1 →
  (row65 x a b c d).getD 2 0=16 →
  (row65 x a b c d).getD 3 0∈[2,3,6,7,8] →
  Profile x.val a.val c.val d.val (row64 x a b c) (row65 x a b c d)

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate x a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (first : (x.val+a.val)/10=1)
    (last : ((row63 x a b).getD 4 0+c.val)/10=1)
    (third : (row65 x a b c d).getD 2 0=16)
    (fourth : (row65 x a b c d).getD 3 0∈[2,3,6,7,8]) :
    Profile x.val a.val c.val d.val (row64 x a b c) (row65 x a b c d) :=
  checked x a b c d first last third fourth

theorem critical_low :
    (norm [15,9,7,18,9] (leftLow 64 (cut 64))).2=1 := by
  decide +kernel

#print axioms certificate
#print axioms critical_low
end W20ScalarT240.Terminal61EightTwelveFifteenClosed
