import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal55SevenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def moving57 (v : Fin 19) (b : Fin 2) : List Nat :=
  (step 56 [14,12,15,9,v.val] b.val).take 4

private def MovingGate (v : Fin 19) (b : Fin 2) : Prop :=
  (v.val+b.val)/10=0 →
  (moving57 v b).getD 3 0∈[10,11,13,15,17] →
  v.val∈[0,1,3,5,7] ∧ moving57 v b=[8,9,5,10+v.val]

private noncomputable instance (v : Fin 19) (b : Fin 2) :
    Decidable (MovingGate v b) := by
  unfold MovingGate
  infer_instance

private theorem moving_gate : ∀ v : Fin 19, ∀ b : Fin 2, MovingGate v b := by
  decide +kernel

/-- New fifth-column moving image with the actual source cut4-zero gate.
The fourth57 cover is supplied separately by an accepted original-caps theorem. -/
theorem moving_certificate (v : Fin 19) (b : Fin 2)
    (source : (v.val+b.val)/10=0)
    (later : (moving57 v b).getD 3 0∈[10,11,13,15,17]) :
    v.val∈[0,1,3,5,7] ∧ moving57 v b=[8,9,5,10+v.val] :=
  moving_gate v b source later

def row56 (m : Nat) (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 55 [7,6,7,m,y.val] a.val).take 5

def row57 (m : Nat) (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 56 (row56 m y a) b.val).take 4

def IncomingProfile (m y a : Nat) (q56 q57 : List Nat) : Prop :=
  ((m=9 ∧ a=1) ∨ (m=14 ∧ a=0)) ∧
  ((y=11 ∧ q56=[14,12,15,9,3] ∧ q57=[8,9,5,13]) ∨
    (y=13 ∧ q56=[14,12,15,9,7] ∧ q57=[8,9,5,17]))

private def IncomingGate (m : Nat) (y : Fin 19) (a b : Fin 2) : Prop :=
  (y.val+a.val)/10=1 →
  ((row56 m y a).getD 4 0+b.val)/10=0 →
  (row57 m y a b).getD 3 0∈[13,17] →
  IncomingProfile m y.val a.val (row56 m y a) (row57 m y a b)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (m : Nat) (y : Fin 19) (a b : Fin 2) :
    Decidable (IncomingGate m y a b) := by
  unfold IncomingGate IncomingProfile
  infer_instance

private theorem nine_gate : ∀ y : Fin 19, ∀ a b : Fin 2, IncomingGate 9 y a b := by
  decide +kernel

private theorem fourteen_gate : ∀ y : Fin 19, ∀ a b : Fin 2, IncomingGate 14 y a b := by
  decide +kernel

/-- New source55 fifth-column correlation. The two omitted suffix inlets
belong to actual55 and actual56 separately; no target57 inlet is substituted. -/
theorem incoming_certificate (m : Nat) (y : Fin 19) (a b : Fin 2)
    (hm : m=9 ∨ m=14)
    (source : (y.val+a.val)/10=1)
    (middle : ((row56 m y a).getD 4 0+b.val)/10=0)
    (later : (row57 m y a b).getD 3 0∈[13,17]) :
    IncomingProfile m y.val a.val (row56 m y a) (row57 m y a b) := by
  rcases hm with rfl | rfl
  · exact nine_gate y a b source middle later
  · exact fourteen_gate y a b source middle later

theorem fifth_not_physical (v : Nat) (h : v∈[0,1,3,5,7])
    (physical : v∈[14,2,8]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h physical
  omega

#print axioms moving_certificate
#print axioms incoming_certificate
#print axioms fifth_not_physical
end W20ScalarT240.Terminal55SevenFifth
