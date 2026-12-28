import P196.W20ScalarT240.Terminal49ThreeNineAlgebra
import P196.W20ScalarT240.OuterThird53PortsFinite

namespace W20ScalarT240.Terminal49FourteenLow
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,3,9,14,x.val] a.val).take 5
def row51 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 x a) b.val).take 5
def row52 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 x a b) c.val).take 5
def row53 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 x a b c) d.val).take 4

private def IncomingGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((row51 x a b).getD 4 0+c.val)/10=0 →
  c.val=0 ∧
  row51 x a b=[6,8,17,17,9] ∧
  row52 x a b c=[13,17,15,15,9] ∧
  row53 x a b c d=[12,14,12,5+d.val]

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (IncomingGate x a b c d) := by
  unfold IncomingGate
  infer_instance

theorem incoming_certificate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    IncomingGate x a b c d := by
  decide +kernel

def row54 (r : Fin 2) (a : Fin 2) : List Nat :=
  (step 53 [12,14,12,5+r.val] a.val).take 4
def row55 (r : Fin 2) (a b : Fin 2) : List Nat :=
  (step 54 (row54 r a) b.val).take 4
def row56 (r : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 r a b) c.val).take 4
def row57 (r : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 r a b c) d.val).take 3

def FutureProfile (r : Fin 2) (a b c d : Fin 2) : Prop :=
  (row57 r a b c d).take 2=[8,7] ∧
  ((row57 r a b c d).getD 2 0∈[0,4] →
    r.val=1 ∧
    (row56 r a b c=[14,12,13,0] ∨ row56 r a b c=[14,12,13,9]) ∧
    row57 r a b c d=[8,7,4])

private def FutureGate (r : Fin 2) (a b c d : Fin 2) : Prop :=
  OuterThird53Ports.CarryHistory 12 ((5+r.val+a.val)/10)
    (((row55 r a b).getD 3 0+c.val)/10)
    (((row56 r a b c).getD 3 0+d.val)/10) →
  FutureProfile r a b c d

private noncomputable instance (r : Fin 2) (a b c d : Fin 2) :
    Decidable (FutureGate r a b c d) := by
  unfold FutureGate FutureProfile OuterThird53Ports.CarryHistory
  infer_instance

theorem future_certificate : ∀ r a b c d : Fin 2, FutureGate r a b c d := by
  decide +kernel

theorem selection_low_fourteen (b c z e : Nat)
    (h : Terminal49ThreeNine.Selection 14 0 b c z e) :
    c=0 ∧ z=12 ∧ e=1 := by
  simpa [Terminal49ThreeNine.Selection] using h

#print axioms incoming_certificate
#print axioms future_certificate
#print axioms selection_low_fourteen
end W20ScalarT240.Terminal49FourteenLow
