import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13NineNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_values : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel
private theorem digit_values : ∀ p : Fin 10,
    p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by
  decide +kernel

def first22 (p : Fin 10) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,13,6,p.val] a.val).take 11
def first23 (p : Fin 10) (a b : Fin 2) : List Nat :=
  (step 22 (first22 p a) b.val).take 11
def first24 (p : Fin 10) (a b c : Fin 2) : List Nat :=
  (step 23 (first23 p a b) c.val).take 11
def first25 (p : Fin 10) (a b c d : Fin 2) : List Nat :=
  (step 24 (first24 p a b c) d.val).take 10

def FirstProfile (p a c e : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  p=9 ∧ a=0 ∧ (c=0 → e=1) ∧
  q22=[18,11,6,18,9,13,18,9,6,13,18] ∧
  q23=[16,11,8,15,9,4,13,8,16,10,13] ∧
  q24=[14,3,18,10,9,10,6,18,13,2,7+c] ∧
  q25=[8,12,10,1,1,7,15,13,6,9+c]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (p a c e : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (FirstProfile p a c e q22 q23 q24 q25) := by
  unfold FirstProfile
  infer_instance

private def FirstGate (p : Fin 10) (a b c d e : Fin 2) : Prop :=
  (p.val+a.val)/10=0 →
  ((first23 p a b).getD 10 0+c.val)/10=1 →
  ((first25 p a b c d).getD 9 0+e.val)/10=1 →
  FirstProfile p.val a.val c.val e.val
    (first22 p a) (first23 p a b) (first24 p a b c) (first25 p a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (p : Fin 10) (a b c d e : Fin 2) :
    Decidable (FirstGate p a b c d e) := by
  unfold FirstGate
  infer_instance

private theorem first0 : ∀ a b c d e : Fin 2, FirstGate 0 a b c d e := by
  decide +kernel
private theorem first1 : ∀ a b c d e : Fin 2, FirstGate 1 a b c d e := by
  decide +kernel
private theorem first2 : ∀ a b c d e : Fin 2, FirstGate 2 a b c d e := by
  decide +kernel
private theorem first3 : ∀ a b c d e : Fin 2, FirstGate 3 a b c d e := by
  decide +kernel
private theorem first4 : ∀ a b c d e : Fin 2, FirstGate 4 a b c d e := by
  decide +kernel
private theorem first5 : ∀ a b c d e : Fin 2, FirstGate 5 a b c d e := by
  decide +kernel
private theorem first6 : ∀ a b c d e : Fin 2, FirstGate 6 a b c d e := by
  decide +kernel
private theorem first7 : ∀ a b c d e : Fin 2, FirstGate 7 a b c d e := by
  decide +kernel
private theorem first8 : ∀ a b c d e : Fin 2, FirstGate 8 a b c d e := by
  decide +kernel
private theorem first9 : ∀ a b c d e : Fin 2, FirstGate 9 a b c d e := by
  decide +kernel

theorem first_certificate (p : Fin 10) (a b c d e : Fin 2)
    (gate21 : (p.val+a.val)/10=0)
    (gate23 : ((first23 p a b).getD 10 0+c.val)/10=1)
    (gate25 : ((first25 p a b c d).getD 9 0+e.val)/10=1) :
    FirstProfile p.val a.val c.val e.val
      (first22 p a) (first23 p a b) (first24 p a b c) (first25 p a b c d) := by
  rcases digit_values p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact first0 a b c d e gate21 gate23 gate25
  · exact first1 a b c d e gate21 gate23 gate25
  · exact first2 a b c d e gate21 gate23 gate25
  · exact first3 a b c d e gate21 gate23 gate25
  · exact first4 a b c d e gate21 gate23 gate25
  · exact first5 a b c d e gate21 gate23 gate25
  · exact first6 a b c d e gate21 gate23 gate25
  · exact first7 a b c d e gate21 gate23 gate25
  · exact first8 a b c d e gate21 gate23 gate25
  · exact first9 a b c d e gate21 gate23 gate25

def late26 (i a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,15,13,6,9+i.val] a.val).take 10
def late27 (i a b : Fin 2) : List Nat :=
  (step 26 (late26 i a) b.val).take 10
def late28 (i a b c : Fin 2) : List Nat :=
  (step 27 (late27 i a b) c.val).take 10
def late29 (i a b c d : Fin 2) : List Nat :=
  (step 28 (late28 i a b c) d.val).take 9
def late30 (i a b c d e : Fin 2) : List Nat :=
  (step 29 (late29 i a b c d) e.val).take 9
def late31 (i a b c d e f : Fin 2) : List Nat :=
  (step 30 (late30 i a b c d e) f.val).take 9

private def LateGate (i a b c d e f g : Fin 2) : Prop :=
  (9+i.val+a.val)/10=1 →
  ((late27 i a b).getD 9 0+c.val)/10=0 →
  ((late29 i a b c d).getD 8 0+e.val)/10=1 →
  ((late30 i a b c d e).getD 8 0+f.val)/10=1 →
  ((late31 i a b c d e f).getD 8 0+g.val)/10=1 → False

private noncomputable instance (i a b c d e f g : Fin 2) :
    Decidable (LateGate i a b c d e f g) := by
  unfold LateGate
  infer_instance

private theorem late00 : ∀ b c d e f g : Fin 2, LateGate 0 0 b c d e f g := by
  decide +kernel
private theorem late01 : ∀ b c d e f g : Fin 2, LateGate 0 1 b c d e f g := by
  decide +kernel
private theorem late10 : ∀ b c d e f g : Fin 2, LateGate 1 0 b c d e f g := by
  decide +kernel
private theorem late11 : ∀ b c d e f g : Fin 2, LateGate 1 1 b c d e f g := by
  decide +kernel

theorem late_excluded (i a b c d e f g : Fin 2)
    (gate25 : (9+i.val+a.val)/10=1)
    (gate27 : ((late27 i a b).getD 9 0+c.val)/10=0)
    (gate29 : ((late29 i a b c d).getD 8 0+e.val)/10=1)
    (gate30 : ((late30 i a b c d e).getD 8 0+f.val)/10=1)
    (gate31 : ((late31 i a b c d e f).getD 8 0+g.val)/10=1) : False := by
  rcases bit_values i with rfl | rfl <;> rcases bit_values a with rfl | rfl
  · exact late00 b c d e f g gate25 gate27 gate29 gate30 gate31
  · exact late01 b c d e f g gate25 gate27 gate29 gate30 gate31
  · exact late10 b c d e f g gate25 gate27 gate29 gate30 gate31
  · exact late11 b c d e f g gate25 gate27 gate29 gate30 gate31

theorem late_without31_escape :
    (9+(0 : Fin 2).val+(1 : Fin 2).val)/10=1 ∧
    ((late27 0 1 0).getD 9 0+0)/10=0 ∧
    ((late29 0 1 0 0 1).getD 8 0+0)/10=1 ∧
    ((late30 0 1 0 0 1 0).getD 8 0+1)/10=1 ∧
    ((late31 0 1 0 0 1 0 1).getD 8 0+0)/10=0 := by
  decide +kernel

theorem late_without30_escape :
    (9+(1 : Fin 2).val+(1 : Fin 2).val)/10=1 ∧
    ((late27 1 1 0).getD 9 0+1)/10=0 ∧
    ((late29 1 1 0 1 0).getD 8 0+1)/10=1 ∧
    ((late30 1 1 0 1 0 1).getD 8 0+0)/10=0 ∧
    ((late31 1 1 0 1 0 1 0).getD 8 0+0)/10=1 := by
  decide +kernel

#print axioms first_certificate
#print axioms late_excluded
#print axioms late_without31_escape
#print axioms late_without30_escape
end W20ScalarT240.Terminal13NineNineClosed
