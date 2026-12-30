import P196.W20ScalarT240.Terminal33NineEightFutureAlgebra

namespace W20ScalarT240.Terminal13NineTenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_values : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

theorem low29 (l : Fin 2) :
    (norm [17,11,12,9,8,15,7,9] l.val).2=0 := by
  rcases bit_values l with rfl | rfl <;> decide +kernel

theorem low30 (l : Fin 2) :
    (norm [15,4,5,9,18,10,16,9] l.val).2=1 := by
  rcases bit_values l with rfl | rfl <;> decide +kernel

def return32 (f g : Fin 2) : List Nat :=
  (step 31 [8,10,9,15,8,10,8,6+f.val] g.val).take 8
def return33 (f g h : Fin 2) : List Nat :=
  (step 32 (return32 f g) h.val).take 7

private def ReturnGate (f g h : Fin 2) : Prop :=
  f.val+g.val=1 →
  return32 f g=[18,1,0,11,18,0,17,13+f.val] ∧
  return33 f g h=[10,1,2,11,9,8,12+f.val]

private noncomputable instance (f g h : Fin 2) : Decidable (ReturnGate f g h) := by
  unfold ReturnGate
  infer_instance

private theorem return_checked : ∀ f g h : Fin 2, ReturnGate f g h := by
  decide +kernel

theorem return_certificate (f g h : Fin 2) (opposite : f.val+g.val=1) :
    return32 f g=[18,1,0,11,18,0,17,13+f.val] ∧
    return33 f g h=[10,1,2,11,9,8,12+f.val] :=
  return_checked f g h opposite

def first34 (i a : Fin 2) : List Nat :=
  (step 33 [10,1,2,11,9,8,12+i.val] a.val).take 7
def first35 (i a b : Fin 2) : List Nat :=
  (step 34 (first34 i a) b.val).take 7
def first36 (i a b c : Fin 2) : List Nat :=
  (step 35 (first35 i a b) c.val).take 7
def first37 (i a b c d : Fin 2) : List Nat :=
  (step 36 (first36 i a b c) d.val).take 6

private theorem high35_checked : ∀ i a b c : Fin 2,
    ((first35 i a b).getD 6 0+c.val)/10=1 := by
  decide +kernel

theorem first_high35 (i a b c : Fin 2) :
    ((first35 i a b).getD 6 0+c.val)/10=1 :=
  high35_checked i a b c

def FirstSelection (i a c d : Nat) (q34 q35 q36 q37 : List Nat) : Prop :=
  i=0 ∧ a=1 ∧ c=1 ∧
  q34=[1,3,5,2,9,18,5] ∧
  q35=[6,4,8,7,12,8,14] ∧
  q36=[13,8,16,15,4,18,9] ∧
  q37=[12,15,13,10,13,8+d]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (i a c d : Nat) (q34 q35 q36 q37 : List Nat) :
    Decidable (FirstSelection i a c d q34 q35 q36 q37) := by
  unfold FirstSelection
  infer_instance

private def FirstGate (i a b c d e : Fin 2) : Prop :=
  ((first37 i a b c d).getD 5 0+e.val)/10=0 →
  FirstSelection i.val a.val c.val d.val
    (first34 i a) (first35 i a b) (first36 i a b c) (first37 i a b c d)

private noncomputable instance (i a b c d e : Fin 2) :
    Decidable (FirstGate i a b c d e) := by
  unfold FirstGate
  infer_instance

private theorem first_zero : ∀ a b c d e : Fin 2, FirstGate 0 a b c d e := by
  decide +kernel
private theorem first_one : ∀ a b c d e : Fin 2, FirstGate 1 a b c d e := by
  decide +kernel

theorem first_certificate (i a b c d e : Fin 2)
    (gate37 : ((first37 i a b c d).getD 5 0+e.val)/10=0) :
    FirstSelection i.val a.val c.val d.val
      (first34 i a) (first35 i a b) (first36 i a b c) (first37 i a b c d) := by
  rcases bit_values i with rfl | rfl
  · exact first_zero a b c d e gate37
  · exact first_one a b c d e gate37

theorem previous_high_ports (a c e g h j : Nat)
    (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat)
    (p : Terminal33NineEightFuture.Profile a c e g h j
      q34 q35 q36 q37 q38 q39 q40 q41) (high35 : c=1) :
    e=0 ∧ g=0 := by
  obtain ⟨_,_,_,_,branches⟩ := p
  rcases branches with one | two | three | four | five
  · have clash : (0 : Nat)=1 := one.2.1.symm.trans high35
    omega
  · have clash : (0 : Nat)=1 := two.2.1.symm.trans high35
    omega
  · have clash : (0 : Nat)=1 := three.2.1.symm.trans high35
    omega
  · have clash : (0 : Nat)=1 := four.2.1.symm.trans high35
    omega
  · exact ⟨five.2.2.1,five.2.2.2.1⟩

def last38 (d e : Fin 2) : List Nat :=
  (step 37 [12,15,13,10,13,8+d.val] e.val).take 6
def last39 (d e f : Fin 2) : List Nat :=
  (step 38 (last38 d e) f.val).take 6

private def LastGate (d e f g : Fin 2) : Prop :=
  (8+d.val+e.val)/10=0 →
  ((last39 d e f).getD 5 0+g.val)/10=0 → False

private noncomputable instance (d e f g : Fin 2) :
    Decidable (LastGate d e f g) := by
  unfold LastGate
  infer_instance

private theorem last_checked : ∀ d e f g : Fin 2, LastGate d e f g := by
  decide +kernel

theorem last_excluded (d e f g : Fin 2)
    (gate37 : (8+d.val+e.val)/10=0)
    (gate39 : ((last39 d e f).getD 5 0+g.val)/10=0) : False :=
  last_checked d e f g gate37 gate39

#print axioms low29
#print axioms low30
#print axioms return_certificate
#print axioms first_high35
#print axioms first_certificate
#print axioms previous_high_ports
#print axioms last_excluded
end W20ScalarT240.Terminal13NineTenClosed
