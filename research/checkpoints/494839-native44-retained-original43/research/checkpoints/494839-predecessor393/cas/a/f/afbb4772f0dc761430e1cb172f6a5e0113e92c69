import P196.W20ScalarT240.Terminal25ZeroZeroFourthFutureAlgebra

namespace W20ScalarT240.Terminal29ZeroSixthFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def InputPort (A y a : Nat) : Prop :=
  (A,y,a)∈[(0,2,1),(0,3,1),(0,3,0),(0,4,0),(0,7,0),(0,7,1),
    (0,8,0),(0,8,1),(0,9,0),(1,9,1),(1,10,0),(1,10,1),
    (1,12,1),(1,14,1),(1,15,0),(1,17,0)]
def FifthProfile (A z w : Nat) : Prop :=
  (A=0 ∧ z=12 ∧ w∈[9,10,11,12,13,14,15,17,18]) ∨
  (A=1 ∧ ((z=12 ∧ w∈[15,16,17]) ∨ (z=13 ∧ w∈[8,9])))

def row30 (A : Fin 2) (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12,14,6+2*A.val,y.val] a.val).take 6
def row31 (A : Fin 2) (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 A y a) b.val).take 6
def row32 (A : Fin 2) (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 A y a b) c.val).take 6
def row33 (A : Fin 2) (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 A y a b c) d.val).take 5

private def Gate (A : Fin 2) (y : Fin 19) (a b c d e : Fin 2) : Prop :=
  (y.val+a.val)/10=A.val →
  ((row31 A y a b).getD 3 0+
    ((row31 A y a b).getD 4 0+((row31 A y a b).getD 5 0+c.val)/10)/10)/10=1 →
  (row33 A y a b c d).take 3=[10,3,6] →
  (((row33 A y a b c d).getD 3 0=12 ∧
      ((row33 A y a b c d).getD 4 0+e.val)/10=1) ∨
   ((row33 A y a b c d).getD 3 0=13 ∧
      ((row33 A y a b c d).getD 4 0+e.val)/10=0)) →
  InputPort A.val y.val a.val ∧
  FifthProfile A.val ((row33 A y a b c d).getD 3 0)
    ((row33 A y a b c d).getD 4 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (A : Fin 2) (y : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate A y a b c d e) := by
  unfold Gate InputPort FifthProfile
  infer_instance

private theorem checked0 : ∀ y : Fin 19, ∀ a b c d e : Fin 2, Gate 0 y a b c d e := by
  decide +kernel
private theorem checked1 : ∀ y : Fin 19, ∀ a b c d e : Fin 2, Gate 1 y a b c d e := by
  decide +kernel

theorem certificate (A : Fin 2) (y : Fin 19) (a b c d e : Fin 2) : Gate A y a b c d e := by
  rcases A with ⟨A,hA⟩
  have cases : A=0 ∨ A=1 := by omega
  rcases cases with rfl | rfl
  · exact checked0 y a b c d e
  · exact checked1 y a b c d e

theorem source_values (A y a : Nat) (p : InputPort A y a) :
    (A=0 ∧ y∈[2,3,4,7,8,9]) ∨ (A=1 ∧ y∈[9,10,12,14,15,17]) := by
  simp only [InputPort,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals rcases p with ⟨rfl,rfl,rfl⟩
  all_goals simp

#print axioms certificate
#print axioms source_values
end W20ScalarT240.Terminal29ZeroSixthFuture
