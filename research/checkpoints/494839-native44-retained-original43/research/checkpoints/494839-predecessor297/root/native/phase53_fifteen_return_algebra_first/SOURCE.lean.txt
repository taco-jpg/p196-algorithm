import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.OuterThird53PortsFinite

namespace W20ScalarT240.Terminal53FifteenReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,14,15,x.val] a.val).take 4
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 4
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 4
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 3

def InitialProfile (x : Fin 19) (a b c d : Fin 2) : Prop :=
  ((row57 x a b c d).take 2=[8,2] ∧
    (row57 x a b c d).getD 2 0∈[9,10,11,12,13,14,15,16,17]) ∨
  ((x.val+a.val)/10=0 ∧ (row57 x a b c d).take 2=[8,9] ∧
    7≤(row57 x a b c d).getD 2 0)

def Profile (x : Fin 19) (a b c d : Fin 2) : Prop :=
  ((x.val=1 ∧ a.val=0) ∨ (x.val=5 ∧ a.val=1)) ∧
  (x.val+a.val)/10=0 ∧ c.val=0 ∧
  row55 x a b=[7,6,3,5] ∧
  row56 x a b c=[14,12,6,10] ∧
  row57 x a b c d=[8,9,7] ∧
  ((row56 x a b c).getD 3 0+d.val)/10=1

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  OuterThird53Ports.CarryHistory 15 ((x.val+a.val)/10)
    (((row55 x a b).getD 3 0+c.val)/10)
    (((row56 x a b c).getD 3 0+d.val)/10) →
  InitialProfile x a b c d ∧
  ((row57 x a b c d).getD 2 0=7 → Profile x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate InitialProfile Profile OuterThird53Ports.CarryHistory
  infer_instance

theorem certificate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate x a b c d := by
  decide +kernel

theorem nine_head_bound (z : Fin 19) (e : Fin 2)
    (h : (step 57 [8,9,z.val] e.val).getD 0 0=16) : z.val≤9 := by
  change 8+(8+(9+(z.val+e.val)/10)/10)%10=16 at h
  have hz := z.isLt
  have he := e.isLt
  omega

#print axioms certificate
#print axioms nine_head_bound
end W20ScalarT240.Terminal53FifteenReturn
