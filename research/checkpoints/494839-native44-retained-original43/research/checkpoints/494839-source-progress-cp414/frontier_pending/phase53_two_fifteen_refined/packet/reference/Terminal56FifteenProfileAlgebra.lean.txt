import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal57NineCompleteAlgebra

namespace W20ScalarT240.Terminal56FifteenProfile
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (w : Fin 19) (d : Fin 2) : List Nat :=
  (step 56 [14,12,15,w.val] d.val).take 3

/-- Actual56 fourth, its cut4, and the same actual57 third. -/
def MovingSelection (w d z : Nat) : Prop :=
  (w,d,z)∈[(1,0,7),(1,1,7),(9,0,5),(10,0,7),(10,1,7)]

private def MovingGate (w : Fin 19) (d : Fin 2) : Prop :=
  ((row57 w d).getD 2 0=5 ∨ (row57 w d).getD 2 0=7) →
    MovingSelection w.val d.val ((row57 w d).getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w : Fin 19) (d : Fin 2) :
    Decidable (MovingGate w d) := by
  unfold MovingGate MovingSelection
  infer_instance

private theorem moving_gate : ∀ w : Fin 19, ∀ d : Fin 2, MovingGate w d := by
  decide +kernel

/-- This new image inverse uses the accepted global five-or-seven restriction. -/
theorem moving_certificate (w : Fin 19) (d : Fin 2)
    (h : (row57 w d).getD 2 0=5 ∨ (row57 w d).getD 2 0=7) :
    MovingSelection w.val d.val ((row57 w d).getD 2 0) :=
  moving_gate w d h

theorem moving_values (w d z : Nat) (h : MovingSelection w d z) :
    w∈[1,9,10] ∧ (z=5 ∨ z=7) := by
  simp only [MovingSelection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide

theorem moving_five (w d z : Nat) (h : MovingSelection w d z) (hz : z=5) :
    w=9 ∧ d=0 := by
  simp only [MovingSelection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem moving_nine (w d z : Nat) (h : MovingSelection w d z) (hw : w=9) :
    d=0 ∧ z=5 := by
  simp only [MovingSelection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

def row56 (z : Fin 10) (x : Fin 19) (c : Fin 2) : List Nat :=
  (step 55 [7,6,z.val,x.val] c.val).take 4

/-- Source55 third/fourth, its cut4, and the same target56 fourth.
The phase56 cut4 is an independent witness in the actual profile. -/
def IncomingSelection (z x c w : Nat) : Prop :=
  z=7 ∧ (x,c,w)∈[(10,1,1),(9,1,9),(14,1,9),(15,0,10)]

private def IncomingGate (z : Fin 10) (x : Fin 19) (c : Fin 2) : Prop :=
  (row56 z x c).take 3=[14,12,15] →
  (row56 z x c).getD 3 0∈[1,9,10] →
  IncomingSelection z.val x.val c.val ((row56 z x c).getD 3 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 10) (x : Fin 19) (c : Fin 2) :
    Decidable (IncomingGate z x c) := by
  unfold IncomingGate IncomingSelection
  infer_instance

private theorem incoming_gate :
    ∀ z : Fin 10, ∀ x : Fin 19, ∀ c : Fin 2, IncomingGate z x c := by
  decide +kernel

/-- The finite source domain is supplied by the actual55 cut2-zero recurrence. -/
theorem incoming_certificate (z : Fin 10) (x : Fin 19) (c : Fin 2)
    (hthree : (row56 z x c).take 3=[14,12,15])
    (hfour : (row56 z x c).getD 3 0∈[1,9,10]) :
    IncomingSelection z.val x.val c.val ((row56 z x c).getD 3 0) :=
  incoming_gate z x c hthree hfour

theorem incoming_values (z x c w : Nat) (h : IncomingSelection z x c w) :
    z=7 ∧ (x+c)/10=1 ∧ x∈[9,10,14,15] := by
  rcases h with ⟨rfl,h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide

theorem incoming_nine (z x c w : Nat) (h : IncomingSelection z x c w)
    (hw : w=9) : z=7 ∧ (x=9 ∨ x=14) ∧ c=1 := by
  have hs := h.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  exact ⟨h.1,by omega,by omega⟩

/-- A symbolic projection of the accepted complete pair-nine selection. -/
theorem later_eight (x a c y : Nat)
    (h : Terminal57NineComplete.Selection x a c y) (hx : x=5) (ha : a=1) :
    y=8 := by
  simp only [Terminal57NineComplete.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  omega

#print axioms moving_certificate
#print axioms moving_values
#print axioms moving_five
#print axioms moving_nine
#print axioms incoming_certificate
#print axioms incoming_values
#print axioms incoming_nine
#print axioms later_eight
end W20ScalarT240.Terminal56FifteenProfile
