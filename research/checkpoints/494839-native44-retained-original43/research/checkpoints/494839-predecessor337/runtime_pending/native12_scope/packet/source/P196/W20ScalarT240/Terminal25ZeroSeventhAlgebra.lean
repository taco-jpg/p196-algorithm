import P196.W20ScalarT240.Terminal29ZeroSixthFutureAlgebra

namespace W20ScalarT240.Terminal25ZeroSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def SourcePort (x a : Nat) : Prop :=
  (x,a)∈[(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(4,0),(4,1),(5,0),(5,1),(6,0),(6,1),(7,0),(7,1),(8,1),(9,0),(11,0),(11,1),(13,1),(15,1),(16,0),(18,0)]

def row26 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,0,0,x.val] a.val).take 7
def row27 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 26 (row26 x a) b.val).take 7
def row28 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 x a b) c.val).take 7
def row29 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 x a b c) d.val).take 6

private def Gate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  ((row27 x a b).getD 6 0+c.val)/10=0 →
  (row29 x a b c d).take 5=[17,11,12,14,6+2*((x.val+a.val)/10)] →
  Terminal29ZeroSixthFuture.InputPort ((x.val+a.val)/10) ((row29 x a b c d).getD 5 0) e.val →
  SourcePort x.val a.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate x a b c d e) := by
  unfold Gate SourcePort Terminal29ZeroSixthFuture.InputPort
  infer_instance

private theorem checked : ∀ x : Fin 19, ∀ a b c d e : Fin 2, Gate x a b c d e := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d e : Fin 2) : Gate x a b c d e :=
  checked x a b c d e

theorem source_exclusions (x a : Nat) (p : SourcePort x a) :
    x≠10 ∧ x≠12 ∧ x≠14 ∧ x≠17 := by
  simp only [SourcePort,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals rcases p with ⟨rfl,rfl⟩
  all_goals decide

#print axioms certificate
#print axioms source_exclusions
end W20ScalarT240.Terminal25ZeroSeventh
