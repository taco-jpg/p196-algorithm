import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (z : Nat) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,13,z,w.val] a.val).take 4
def row67 (z : Nat) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 z w a) b.val).take 4
def row68 (z : Nat) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 z w a b) c.val).take 4
def row69 (z : Nat) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 z w a b c) d.val).take 3

def EightSource (w a b : Nat) (q66 : List Nat) : Prop :=
  ((w=9 ∨ w=14) ∧ a=1 ∧ b=1 ∧ q66=[11,6,18,9]) ∨
  (w=10 ∧ a=0 ∧ q66=[11,6,18,0])

private instance (w a b : Nat) (q66 : List Nat) :
    Decidable (EightSource w a b q66) := by
  unfold EightSource
  infer_instance

def EightProfile (w a b c d : Nat) (q66 q67 q68 q69 : List Nat) : Prop :=
  EightSource w a b q66 ∧ c=0 ∧ d=1 ∧
  q67=[11,8,15,9] ∧ q68=[3,18,10,9] ∧ q69=[12,10,1]

private instance (w a b c d : Nat) (q66 q67 q68 q69 : List Nat) :
    Decidable (EightProfile w a b c d q66 q67 q68 q69) := by
  unfold EightProfile
  infer_instance

private def EightGate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=1 →
  ((row67 8 w a b).getD 3 0+c.val)/10=0 →
  (row69 8 w a b c d).getD 2 0∈[1,3,5,7,11,13,15,17] →
  EightProfile w.val a.val b.val c.val d.val
    (row66 8 w a) (row67 8 w a b) (row68 8 w a b c) (row69 8 w a b c d)

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (EightGate w a b c d) := by
  unfold EightGate
  infer_instance

private theorem eight_checked : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    EightGate w a b c d := by
  decide +kernel

/-- The new69 cover selects a correlated surviving port; it does not
exclude the whole65 third8 entry. The middle inlet b stays free at w10. -/
theorem eight_image (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=1)
    (last : ((row67 8 w a b).getD 3 0+c.val)/10=0)
    (future : (row69 8 w a b c d).getD 2 0∈[1,3,5,7,11,13,15,17]) :
    EightProfile w.val a.val b.val c.val d.val
      (row66 8 w a) (row67 8 w a b) (row68 8 w a b c) (row69 8 w a b c d) :=
  eight_checked w a b c d first last future

theorem eight_source_ports (w a b : Nat) (q66 : List Nat)
    (h : EightSource w a b q66) :
    ((w=9 ∨ w=14) ∧ a=1 ∧ b=1) ∨ (w=10 ∧ a=0) := by
  rcases h with ⟨hw,ha,hb,_⟩ | ⟨hw,ha,_⟩
  · exact Or.inl ⟨hw,ha,hb⟩
  · exact Or.inr ⟨hw,ha⟩

private theorem six_nine_checked : ∀ a b c d : Fin 2,
    (9+a.val)/10=0 →
    row66 6 9 a=[11,6,13,18] ∧
    row67 6 9 a b=[11,8,10,13] ∧
    row68 6 9 a b c=[3,18,1,7+c.val] ∧
    row69 6 9 a b c d=[12,10,8+c.val] ∧
    (row69 6 9 a b c d).getD 2 0∈[8,9] := by
  decide +kernel

theorem six_nine_image (w : Fin 19) (a b c d : Fin 2)
    (hw : w.val=9) (first : (w.val+a.val)/10=0) :
    row66 6 w a=[11,6,13,18] ∧
    row67 6 w a b=[11,8,10,13] ∧
    row68 6 w a b c=[3,18,1,7+c.val] ∧
    row69 6 w a b c d=[12,10,8+c.val] ∧
    (row69 6 w a b c d).getD 2 0∈[8,9] := by
  have h : w=(9 : Fin 19) := Fin.ext hw
  subst w
  exact six_nine_checked a b c d first

/-- This literal relaxed witness refutes the withdrawn blanket image
claim. It is not asserted to extend to a complete actual caps cycle. -/
theorem withdrawn_eight_counterexample :
    (10+(0 : Fin 2).val)/10=1 ∧
    ((row67 8 10 0 0).getD 3 0+(0 : Fin 2).val)/10=0 ∧
    row66 8 10 0=[11,6,18,0] ∧
    row67 8 10 0 0=[11,8,15,9] ∧
    row68 8 10 0 0 0=[3,18,10,9] ∧
    row69 8 10 0 0 0 1=[12,10,1] ∧
    (row69 8 10 0 0 0 1).getD 2 0∉[8,9,10] := by
  decide +kernel


/-- The rejected predecessor omitted source14. This literal path has
the SAME second69=10 family as source9; a family-only gate cannot remove it.
No complete caps cycle is asserted. -/
theorem omitted_fourteen_counterexample :
    (14+(1 : Fin 2).val)/10=1 ∧
    ((row67 8 14 1 1).getD 3 0+(0 : Fin 2).val)/10=0 ∧
    row66 8 14 1=[11,6,18,9] ∧
    row67 8 14 1 1=[11,8,15,9] ∧
    row68 8 14 1 1 0=[3,18,10,9] ∧
    row69 8 14 1 1 0 1=[12,10,1] ∧
    (row69 8 14 1 1 0 1).getD 2 0∈[1,3,5,7,11,13,15,17] ∧
    ¬ ((14 : Nat)=9 ∨ 14=10) := by
  decide +kernel

#print axioms eight_image
#print axioms eight_source_ports
#print axioms six_nine_image
#print axioms withdrawn_eight_counterexample
#print axioms omitted_fourteen_counterexample
end W20ScalarT240.Terminal65ThirteenNext
