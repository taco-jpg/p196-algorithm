import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13FifteenFourteenColumn
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def incoming16 (z : Fin 19) (u : Fin 2) : List Nat :=
  (step 15 [8,11,6,11,13,13,7,z.val] u.val).take 8

def incoming17 (z : Fin 19) (u v : Fin 2) : List Nat :=
  (step 16 (incoming16 z u) v.val).take 7

private def IncomingGate (z : Fin 19) (u v : Fin 2) : Prop :=
  (z.val+u.val)/10=1 → (incoming17 z u v).getD 6 0≤15

private noncomputable instance (z : Fin 19) (u v : Fin 2) :
    Decidable (IncomingGate z u v) := by
  unfold IncomingGate
  infer_instance

private theorem incoming_finite : ∀ (z : Fin 19) (u v : Fin 2),
    IncomingGate z u v := by decide +kernel

theorem incoming_upper (z : Fin 19) (u v : Fin 2)
    (gate : (z.val+u.val)/10=1) : (incoming17 z u v).getD 6 0≤15 :=
  incoming_finite z u v gate

def row18 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,11,15,14,y.val] a.val).take 7

def row19 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 y a) b.val).take 7

def row20 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 y a b) c.val).take 7

def row21 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 y a b c) d.val).take 6

def Profile (y a c d e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  y=13 ∧ a=1 ∧ c=1 ∧ d=0 ∧ e=1 ∧
  q18=[1,15,17,3,12,10,8] ∧
  q19=[6,7,14,11,6,4,9] ∧
  q20=[12,15,9,3,13,9,9] ∧
  q21=[9,5,13,7,3,9]

private def SeedGate (y : Fin 19) (a b c : Fin 2) : Prop :=
  y.val≤15 →
  (y.val+a.val)/10=1 →
  ((row19 y a b).getD 6 0+c.val)/10=1 →
  y.val=13 ∧ a.val=1 ∧ c.val=1 ∧
  row18 y a=[1,15,17,3,12,10,8] ∧ row19 y a b=[6,7,14,11,6,4,9]

private noncomputable instance (y : Fin 19) (a b c : Fin 2) :
    Decidable (SeedGate y a b c) := by
  unfold SeedGate
  infer_instance

private theorem seed_finite : ∀ (y : Fin 19) (a b c : Fin 2),
    SeedGate y a b c := by decide +kernel

private def TailGate (b d e : Fin 2) : Prop :=
  ((row20 (13 : Fin 19) 1 b 1).getD 6 0+d.val)/10=0 →
  ((row21 (13 : Fin 19) 1 b 1 d).getD 5 0+e.val)/10=1 →
  d.val=0 ∧ e.val=1 ∧
  row20 (13 : Fin 19) 1 b 1=[12,15,9,3,13,9,9] ∧
  row21 (13 : Fin 19) 1 b 1 d=[9,5,13,7,3,9]

private noncomputable instance (b d e : Fin 2) :
    Decidable (TailGate b d e) := by
  unfold TailGate
  infer_instance

private theorem tail_finite : ∀ b d e : Fin 2, TailGate b d e := by
  decide +kernel

/-- Separate incoming and outgoing inlets are joined only through the
same seventh coefficient and the four stated adjacent-cut equations. -/
theorem certificate (y : Fin 19) (a b c d e : Fin 2)
    (upper : y.val≤15)
    (gate17 : (y.val+a.val)/10=1)
    (gate19 : ((row19 y a b).getD 6 0+c.val)/10=1)
    (gate20 : ((row20 y a b c).getD 6 0+d.val)/10=0)
    (gate21 : ((row21 y a b c d).getD 5 0+e.val)/10=1) :
    Profile y.val a.val c.val d.val e.val
      (row18 y a) (row19 y a b) (row20 y a b c) (row21 y a b c d) := by
  obtain ⟨y13,a1,c1,q18,q19⟩ := seed_finite y a b c upper gate17 gate19
  have fy : y=(13 : Fin 19) := Fin.ext y13
  have fa : a=(1 : Fin 2) := Fin.ext a1
  have fc : c=(1 : Fin 2) := Fin.ext c1
  subst y
  subst a
  subst c
  obtain ⟨d0,e1,q20,q21⟩ := tail_finite b d e gate20 gate21
  exact ⟨rfl,rfl,rfl,d0,e1,q18,q19,q20,q21⟩

#print axioms incoming_upper
#print axioms certificate
end W20ScalarT240.Terminal13FifteenFourteenColumn
