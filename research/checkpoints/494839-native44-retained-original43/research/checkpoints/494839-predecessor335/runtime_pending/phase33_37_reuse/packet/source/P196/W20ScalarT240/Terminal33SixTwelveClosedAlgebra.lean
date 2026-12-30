import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal33SixTwelveClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def early34 (a : Fin 2) : List Nat :=
  (step 33 [10,3,6,12] a.val).take 4
def early35 (a b : Fin 2) : List Nat :=
  (step 34 (early34 a) b.val).take 4
def early36 (a b c : Fin 2) : List Nat :=
  (step 35 (early35 a b) c.val).take 4

theorem twelve_selection : ∀ a b c : Fin 2,
    ((early35 a b).getD 3 0+c.val)/10=1 →
    a.val=1 ∧ c.val=1 ∧
    early34 a=[1,7,13,5] ∧ early35 a b=[6,8,11,9] ∧
    early36 a b c=[13,17,3,0] := by
  decide +kernel

theorem short37 : ∀ r : Fin 2,
    (step 36 [13,17,3,0] r.val).take 3=[12,11,3] := by
  decide +kernel

theorem pair_eleven (u : Nat) (he : 11+4*u=11) : u=0 := by omega

theorem three_ports (a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Terminal37TripleFuture.Profile 0 3 a b c v w q38 q39 q40 q41) :
    a=1 ∧ v=0 := by
  rcases p.2.2 with low | high
  · rcases low.2.1 with first | second
    · exact ⟨first.2,low.1⟩
    · have bad : (3:Nat)=8 := second.1
      omega
  · rcases high.2.2.1 with bad | bad <;> omega

def late37 (z : Fin 19) (d : Fin 2) : List Nat :=
  (step 36 [13,17,3,0,z.val] d.val).take 4
def late38 (z : Fin 19) (d a : Fin 2) : List Nat :=
  (step 37 (late37 z d) a.val).take 4
def late39 (z : Fin 19) (d a b : Fin 2) : List Nat :=
  (step 38 (late38 z d a) b.val).take 4
def late40 (z : Fin 19) (d a b c : Fin 2) : List Nat :=
  (step 39 (late39 z d a b) c.val).take 4
def late41 (z : Fin 19) (d a b c h : Fin 2) : List Nat :=
  (step 40 (late40 z d a b c) h.val).take 3

def LateGate (z : Fin 19) (d a b c h e : Fin 2) : Prop :=
  ((late37 z d).getD 3 0+a.val)/10=1 →
  ((late41 z d a b c h).getD 2 0+e.val)/10=0 →
  z.val=9 ∧ d.val=1 ∧ a.val=1

private noncomputable instance (z : Fin 19) (d a b c h e : Fin 2) :
    Decidable (LateGate z d a b c h e) := by
  unfold LateGate
  infer_instance

private theorem cell0 : ∀ d a b c h e : Fin 2, LateGate 0 d a b c h e := by
  decide +kernel
private theorem cell1 : ∀ d a b c h e : Fin 2, LateGate 1 d a b c h e := by
  decide +kernel
private theorem cell2 : ∀ d a b c h e : Fin 2, LateGate 2 d a b c h e := by
  decide +kernel
private theorem cell3 : ∀ d a b c h e : Fin 2, LateGate 3 d a b c h e := by
  decide +kernel
private theorem cell4 : ∀ d a b c h e : Fin 2, LateGate 4 d a b c h e := by
  decide +kernel
private theorem cell5 : ∀ d a b c h e : Fin 2, LateGate 5 d a b c h e := by
  decide +kernel
private theorem cell6 : ∀ d a b c h e : Fin 2, LateGate 6 d a b c h e := by
  decide +kernel
private theorem cell7 : ∀ d a b c h e : Fin 2, LateGate 7 d a b c h e := by
  decide +kernel
private theorem cell8 : ∀ d a b c h e : Fin 2, LateGate 8 d a b c h e := by
  decide +kernel
private theorem cell9 : ∀ d a b c h e : Fin 2, LateGate 9 d a b c h e := by
  decide +kernel
private theorem cell10 : ∀ d a b c h e : Fin 2, LateGate 10 d a b c h e := by
  decide +kernel
private theorem cell11 : ∀ d a b c h e : Fin 2, LateGate 11 d a b c h e := by
  decide +kernel
private theorem cell12 : ∀ d a b c h e : Fin 2, LateGate 12 d a b c h e := by
  decide +kernel
private theorem cell13 : ∀ d a b c h e : Fin 2, LateGate 13 d a b c h e := by
  decide +kernel
private theorem cell14 : ∀ d a b c h e : Fin 2, LateGate 14 d a b c h e := by
  decide +kernel
private theorem cell15 : ∀ d a b c h e : Fin 2, LateGate 15 d a b c h e := by
  decide +kernel
private theorem cell16 : ∀ d a b c h e : Fin 2, LateGate 16 d a b c h e := by
  decide +kernel
private theorem cell17 : ∀ d a b c h e : Fin 2, LateGate 17 d a b c h e := by
  decide +kernel
private theorem cell18 : ∀ d a b c h e : Fin 2, LateGate 18 d a b c h e := by
  decide +kernel

theorem late_selection (z : Fin 19) (d a b c h e : Fin 2) :
    LateGate z d a b c h e := by
  rcases z with ⟨z,hz⟩
  have cases : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell0 d a b c h e
  · exact cell1 d a b c h e
  · exact cell2 d a b c h e
  · exact cell3 d a b c h e
  · exact cell4 d a b c h e
  · exact cell5 d a b c h e
  · exact cell6 d a b c h e
  · exact cell7 d a b c h e
  · exact cell8 d a b c h e
  · exact cell9 d a b c h e
  · exact cell10 d a b c h e
  · exact cell11 d a b c h e
  · exact cell12 d a b c h e
  · exact cell13 d a b c h e
  · exact cell14 d a b c h e
  · exact cell15 d a b c h e
  · exact cell16 d a b c h e
  · exact cell17 d a b c h e
  · exact cell18 d a b c h e

theorem low_exit_zero (l : Nat) (hl : l≤1) :
    (norm [13,17,3,0,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

#print axioms twelve_selection
#print axioms short37
#print axioms pair_eleven
#print axioms three_ports
#print axioms late_selection
#print axioms low_exit_zero
end W20ScalarT240.Terminal33SixTwelveClosed
