import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.OuterJoint53To61Finite
import P196.W20ScalarT240.OuterThird53PortsFinite

namespace W20ScalarT240.Terminal49EightSixFive
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,8,6,5,z.val] a.val).take 5
def row51 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 z a) b.val).take 5
def row52 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 z a b) c.val).take 5
def row53 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 z a b c) d.val).take 4

def incoming53 : List (List Nat) :=
  [[12,10,4,9],[12,10,4,10],[12,10,4,11],
   [12,10,5,2],[12,10,5,3],[12,10,5,4]]

def FifthSelection (z a : Nat) : Prop :=
  (z=10 ∧ a=1) ∨ (z=13 ∧ a=0) ∨
  (z=15 ∧ a=0) ∨ (z=17 ∧ a=1)

def IncomingGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row51 z a b).getD 2 0+
    ((row51 z a b).getD 3 0+((row51 z a b).getD 4 0+c.val)/10)/10)/10=1 →
  (row50 z a).take 2=[0,17] →
  (row51 z a b).take 2=[6,8] →
  (row52 z a b c).take 2=[13,17] →
  OuterJoint53To61.JointPair ((row53 z a b c d).getD 1 0)
    ((row53 z a b c d).getD 2 0) →
  ((row53 z a b c d).getD 2 0=4 → 9≤(row53 z a b c d).getD 3 0) →
  row53 z a b c d ∈ incoming53 ∧
    (row53 z a b c d=[12,10,4,9] → FifthSelection z.val a.val)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (IncomingGate z a b c d) := by
  unfold IncomingGate OuterJoint53To61.JointPair
    OuterJoint53To61.third10 OuterJoint53To61.third14 FifthSelection
  infer_instance

/-- New incoming49 fifth-column attachment; the old fourth census is not rerun. -/
theorem incoming_certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    IncomingGate z a b c d := by
  decide +kernel

def row54 (q : List Nat) (a : Fin 2) : List Nat := (step 53 q a.val).take 4
def row55 (q : List Nat) (a b : Fin 2) : List Nat :=
  (step 54 (row54 q a) b.val).take 4
def row56 (q : List Nat) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 q a b) c.val).take 4
def row57 (q : List Nat) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 q a b c) d.val).take 3

def GoodMiddle (q : List Nat) (a b c d : Fin 2) : Prop :=
  q=[12,10,4,9] ∧ a.val=1 ∧ b.val=0 ∧ c.val=0 ∧
  row54 q a=[5,1,10,9] ∧ row55 q a b=[7,6,2,0] ∧
  row56 q a b c=[14,12,4,0] ∧ row57 q a b c d=[8,7,4]

def MiddleGate (q : List Nat) (a b c d : Fin 2) : Prop :=
  OuterThird53Ports.CarryHistory (q.getD 2 0)
    ((q.getD 3 0+a.val)/10)
    (((row55 q a b).getD 3 0+c.val)/10)
    (((row56 q a b c).getD 3 0+d.val)/10) →
  GoodMiddle q a b c d ∨
  ((row57 q a b c d).take 2=[8,9] ∧
    (row57 q a b c d).getD 2 0∈[8,9,10,11,12,13,14,15]) ∨
  ((row57 q a b c d).take 2=[8,7] ∧
    (row57 q a b c d).getD 2 0∉[0,4])

set_option synthInstance.maxSize 16384 in
private noncomputable instance (q : List Nat) (a b c d : Fin 2) :
    Decidable (MiddleGate q a b c d) := by
  unfold MiddleGate GoodMiddle OuterThird53Ports.CarryHistory
  infer_instance

private theorem middle_4_9 : ∀ a b c d : Fin 2,
    MiddleGate [12,10,4,9] a b c d := by decide +kernel
private theorem middle_4_10 : ∀ a b c d : Fin 2,
    MiddleGate [12,10,4,10] a b c d := by decide +kernel
private theorem middle_4_11 : ∀ a b c d : Fin 2,
    MiddleGate [12,10,4,11] a b c d := by decide +kernel
private theorem middle_5_2 : ∀ a b c d : Fin 2,
    MiddleGate [12,10,5,2] a b c d := by decide +kernel
private theorem middle_5_3 : ∀ a b c d : Fin 2,
    MiddleGate [12,10,5,3] a b c d := by decide +kernel
private theorem middle_5_4 : ∀ a b c d : Fin 2,
    MiddleGate [12,10,5,4] a b c d := by decide +kernel

/-- New same-row incoming53 alternatives are closed by accepted57 domains.
This is a short transport lemma, not the older global53 prefixChainB census. -/
theorem middle_certificate (q : List Nat) (hq : q∈incoming53)
    (a b c d : Fin 2) : MiddleGate q a b c d := by
  simp only [incoming53,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact middle_4_9 a b c d
  · exact middle_4_10 a b c d
  · exact middle_4_11 a b c d
  · exact middle_5_2 a b c d
  · exact middle_5_3 a b c d
  · exact middle_5_4 a b c d

theorem bad_nine_split (z : Nat) (hz : z∈[8,9,10,11,12,13,14,15]) :
    (z∈[7,8,9,10] ∧ z≠7) ∨ z∈[11,12,13,14,15] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  omega

#print axioms incoming_certificate
#print axioms middle_certificate
#print axioms bad_nine_split
end W20ScalarT240.Terminal49EightSixFive

