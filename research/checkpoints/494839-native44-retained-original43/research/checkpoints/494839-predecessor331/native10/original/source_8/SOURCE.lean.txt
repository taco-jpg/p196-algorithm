import P196.W20ScalarT240.Terminal29NineFifthAlgebra
import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal33OneTenFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (a : Fin 2) : List Nat :=
  (step 33 [10,1,1,10] a.val).take 4
def row35 (a b : Fin 2) : List Nat :=
  (step 34 (row34 a) b.val).take 4
def row36 (a b c : Fin 2) : List Nat :=
  (step 35 (row35 a b) c.val).take 4
def row37 (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 a b c) d.val).take 3

def TraceProfile (a c d : Nat) (q34 q35 q36 q37 : List Nat) : Prop :=
  (a=0 ∧ c=0 ∧ q34=[1,3,3,0] ∧ q35=[6,4,6,3] ∧
    q36=[13,8,12,6] ∧ q37=[12,11,9]) ∨
  (a=1 ∧ c=1 ∧ d=1 ∧ q35=[6,4,6,4] ∧
    q36=[13,8,12,9] ∧ q37=[12,11,3])

private def Gate (a b c d : Fin 2) : Prop :=
  Terminal37TripleFuture.ThirdCover 0 ((row37 a b c d).getD 2 0) →
  TraceProfile a.val c.val d.val (row34 a) (row35 a b) (row36 a b c) (row37 a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (a b c d : Fin 2) : Decidable (Gate a b c d) := by
  unfold Gate TraceProfile Terminal37TripleFuture.ThirdCover
  infer_instance

/-- A new four-edge/four-bit implication, without any saved classifier replay. -/
private theorem checked : ∀ a b c d : Fin 2, Gate a b c d := by
  decide +kernel

theorem certificate (a b c d : Fin 2)
    (later : Terminal37TripleFuture.ThirdCover 0 ((row37 a b c d).getD 2 0)) :
    TraceProfile a.val c.val d.val (row34 a) (row35 a b) (row36 a b c) (row37 a b c d) :=
  checked a b c d later

theorem low_three_port (a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile 0 3 a b c v w q38 q39 q40 q41) : a=1 := by
  rcases p.2.2 with low | high
  · rcases low.2.1 with first | other
    · exact first.2
    · have impossible := other.1
      omega
  · have impossible := high.2.2.1
    omega

theorem low_nine_future (a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile 0 9 a b c v w q38 q39 q40 q41) :
    a=0 ∧ b=1 ∧ v=1 ∧ w=c ∧
    q38=[6,3,9] ∧ q39=[10,9,13] ∧ q40=[2,0,7+c] ∧ q41=[2,7+c] := by
  rcases p.2.2 with low | high
  · have impossible := low.2.1
    omega
  · have az := high.2.2.2.1
    refine ⟨az,high.2.2.2.2.1,high.1,p.1,?_,
      high.2.2.2.2.2.1,high.2.2.2.2.2.2.1,high.2.2.2.2.2.2.2⟩
    simpa only [az] using p.2.1

#print axioms certificate
#print axioms low_three_port
#print axioms low_nine_future
end W20ScalarT240.Terminal33OneTenFuture
