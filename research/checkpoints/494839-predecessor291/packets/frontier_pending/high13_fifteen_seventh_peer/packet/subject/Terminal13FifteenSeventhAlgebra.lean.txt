import P196.W20ScalarT240.Terminal13TwelveSixthAlgebra

namespace W20ScalarT240.Terminal13FifteenSeventh
open ExceptionalPrefix Terminal76Boundary Terminal13TwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def digit14 (y : Fin 19) (e : Fin 2) : Nat :=
  (y.val+1)%10+(y.val+e.val)%10

def row14 (i : Fin 2) (y : Fin 19) (e : Fin 2) : List Nat :=
  [17,12,12,17,5,8+9*i.val,digit14 y e]

def row15 (i : Fin 2) (y : Fin 19) (e b : Fin 2) : List Nat :=
  (step 14 (row14 i y e) b.val).take 7

def next16 (r c : Nat) : Nat := (r+1)%10+(r+c)%10
def next17 (r c d : Nat) : Nat :=
  next16 r c%10+7+(next16 r c+d)/10

theorem source_fourteen_sixth : ∀ i : Fin 2,
    sixth14 (13+5*i.val) (1-i.val)=8+9*i.val := by
  decide +kernel

private def EarlyGate (i : Fin 2) (y : Fin 19) (e b : Fin 2) : Prop :=
  (y.val+e.val)/10=1-i.val →
  row15 i y e b=[8,11,6,11,13,13,(row15 i y e b).getD 6 0] ∧
  7≤(row15 i y e b).getD 6 0 ∧
  (row15 i y e b).getD 6 0≤18

private noncomputable instance (i : Fin 2) (y : Fin 19) (e b : Fin 2) :
    Decidable (EarlyGate i y e b) := by
  unfold EarlyGate
  infer_instance

private theorem early0 : ∀ (y : Fin 19) (e b : Fin 2),
    EarlyGate 0 y e b := by decide +kernel

private theorem early1 : ∀ (y : Fin 19) (e b : Fin 2),
    EarlyGate 1 y e b := by decide +kernel

theorem early_rows_lower (i : Fin 2) (y : Fin 19) (e b : Fin 2)
    (gate : (y.val+e.val)/10=1-i.val) :
    row15 i y e b=[8,11,6,11,13,13,(row15 i y e b).getD 6 0] ∧
    7≤(row15 i y e b).getD 6 0 ∧
    (row15 i y e b).getD 6 0≤18 := by
  have icases : i.val=0 ∨ i.val=1 := by
    have bound := i.isLt
    omega
  rcases icases with h | h
  · have ieq : i=0 := Fin.ext h
    subst i
    exact early0 y e b gate
  · have ieq : i=1 := Fin.ext h
    subst i
    exact early1 y e b gate

theorem late_rows_bounds : ∀ (r : Fin 10) (c d : Fin 2),
    7≤r.val → (r.val+c.val)/10=0 →
    step 15 [8,11,6,11,13,13,r.val] c.val=
      [17,2,14,3,8,7,next16 r.val c.val] ∧
    step 16 [17,2,14,3,8,7,next16 r.val c.val] d.val=
      [10,7,8,11,15,next17 r.val c.val d.val] ∧
    13≤next17 r.val c.val d.val ∧ next17 r.val c.val d.val≤17 := by
  decide +kernel

def LateSelection (r c u v : Nat) : Prop :=
  (r=7 ∧ c=1 ∧ u=16 ∧ v=14) ∨
  (r=8 ∧ c=0 ∧ u=17 ∧ v=15)

private noncomputable instance (r c u v : Nat) : Decidable (LateSelection r c u v) := by
  unfold LateSelection
  infer_instance

theorem late_selection : ∀ (r : Fin 10) (c d : Fin 2),
    7≤r.val → (r.val+c.val)/10=0 →
    (next17 r.val c.val d.val=14 ∨ next17 r.val c.val d.val=15) →
    LateSelection r.val c.val (next16 r.val c.val) (next17 r.val c.val d.val) := by
  decide +kernel

#print axioms source_fourteen_sixth
#print axioms early_rows_lower
#print axioms late_rows_bounds
#print axioms late_selection
end W20ScalarT240.Terminal13FifteenSeventh
