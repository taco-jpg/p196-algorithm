import P196.W20ScalarT240.Terminal49LowSixAlgebra
import P196.W20ScalarT240.OuterThird53PortsFinite

namespace W20ScalarT240.Terminal49LowSixLater53
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (k : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,14,10+k.val,x.val] a.val).take 4
def row55 (k : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 k x a) b.val).take 4
def row56 (k : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 k x a b) c.val).take 4
def row57 (k : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 k x a b c) d.val).take 3

def Result (k x : Nat) (q57 : List Nat) : Prop :=
  (k=0 ∧ q57.take 2=[8,9] ∧ q57.getD 2 0∈[11,12,13,14,15]) ∨
  (k=1 ∧ x∈[7,8,9] ∧ q57.take 2=[8,2] ∧
    q57.getD 2 0∈[9,10,11,12,13,14,15,16,17])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (k x : Nat) (q57 : List Nat) :
    Decidable (Result k x q57) := by
  unfold Result
  infer_instance

private def Gate (k : Fin 2) (x : Fin 19) (a b c d : Fin 2) : Prop :=
  Terminal49LowSix.Selection (10+k.val) x.val →
  OuterThird53Ports.CarryHistory (10+k.val)
    ((x.val+a.val)/10)
    (((row55 k x a b).getD 3 0+c.val)/10)
    (((row56 k x a b c).getD 3 0+d.val)/10) →
  Result k.val x.val (row57 k x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (k : Fin 2) (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate k x a b c d) := by
  unfold Gate OuterThird53Ports.CarryHistory
  infer_instance

private theorem ten : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 0 x a b c d := by
  decide +kernel

private theorem eleven : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate 1 x a b c d := by
  decide +kernel

/-- A new join of the forced incoming49 branch with actual53 carry history.
Earlier standalone53 support is prior work; no old numerical census is rerun. -/
theorem certificate (k : Fin 2) (x : Fin 19) (a b c d : Fin 2) :
    Gate k x a b c d := by
  have hk : k=0 ∨ k=1 := by
    have h := k.isLt
    have hv : k.val=0 ∨ k.val=1 := by omega
    exact hv.elim (fun e => Or.inl (Fin.ext e)) (fun e => Or.inr (Fin.ext e))
  rcases hk with rfl | rfl
  · exact ten x a b c d
  · exact eleven x a b c d

#print axioms certificate
end W20ScalarT240.Terminal49LowSixLater53
