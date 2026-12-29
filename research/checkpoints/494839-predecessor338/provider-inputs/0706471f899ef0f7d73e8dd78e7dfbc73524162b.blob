import P196.W20ScalarT240.Terminal29NineFifthAlgebra
import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal33TwoElevenFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (a : Fin 2) : List Nat :=
  (step 33 [10,1,2,11] a.val).take 4
def row35 (a b : Fin 2) : List Nat :=
  (step 34 (row34 a) b.val).take 4
def row36 (a b c : Fin 2) : List Nat :=
  (step 35 (row35 a b) c.val).take 4
def row37 (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 a b c) d.val).take 3

def TraceProfile (a c : Nat) (q34 q35 q36 q37 : List Nat) : Prop :=
  a=0 ∧ c=1 ∧ q34=[1,3,5,2] ∧ q35=[6,4,8,7] ∧
    q36=[13,8,16,15] ∧ q37=[12,15,13]

private def Gate (a b c d : Fin 2) : Prop :=
  (row37 a b c d).getD 2 0=13 →
  TraceProfile a.val c.val (row34 a) (row35 a b) (row36 a b c) (row37 a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (a b c d : Fin 2) : Decidable (Gate a b c d) := by
  unfold Gate TraceProfile
  infer_instance

/-- The sixteen new suffix assignments retain both independent intermediate bits. -/
private theorem checked : ∀ a b c d : Fin 2, Gate a b c d := by
  decide +kernel

theorem certificate (a b c d : Fin 2)
    (later : (row37 a b c d).getD 2 0=13) :
    TraceProfile a.val c.val (row34 a) (row35 a b) (row36 a b c) (row37 a b c d) :=
  checked a b c d later

theorem high_thirteen_future (a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile 1 13 a b c v w q38 q39 q40 q41) :
    a=1 ∧ v=0 ∧ w=c ∧
    q38=[6,12,8] ∧ q39=[10,9,11] ∧ q40=[2,0,3+c] ∧ q41=[2,3+c] := by
  rcases p.2.2 with low | high
  · obtain ⟨vz,alternatives,q39,q40,q41⟩ := low
    have ao : a=1 := by
      rcases alternatives with first | other
      · exact first.2
      · have impossible := other.1
        omega
    refine ⟨ao,vz,p.1,?_,q39,q40,q41⟩
    simpa only [ao] using p.2.1
  · have impossible := high.2.1
    omega

#print axioms certificate
#print axioms high_thirteen_future
end W20ScalarT240.Terminal33TwoElevenFuture
