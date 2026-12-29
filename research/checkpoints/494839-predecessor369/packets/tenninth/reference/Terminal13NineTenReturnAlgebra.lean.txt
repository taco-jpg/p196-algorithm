import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13NineTenReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def first22 : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,13,9] 0).take 10
def first23 (b : Fin 2) : List Nat :=
  (step 22 first22 b.val).take 10
def first24 (b c : Fin 2) : List Nat :=
  (step 23 (first23 b) c.val).take 10
def first25 (b c d : Fin 2) : List Nat :=
  (step 24 (first24 b c) d.val).take 9

def FirstProfile (b c : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  q22=[18,11,6,18,9,13,18,9,6,9] ∧
  q23=[16,11,8,15,9,4,13,8,16,15+b] ∧
  q24=[14,3,18,10,9,10,6,18,13,11+2*b+c] ∧
  q25=[8,12,10,1,1,7,15,13,6+2*b+c]

private noncomputable instance (b c : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (FirstProfile b c q22 q23 q24 q25) := by
  unfold FirstProfile
  infer_instance

private theorem first_checked : ∀ b c d : Fin 2,
    FirstProfile b.val c.val first22 (first23 b) (first24 b c) (first25 b c d) := by
  decide +kernel

theorem first_certificate (b c d : Fin 2) :
    FirstProfile b.val c.val first22 (first23 b) (first24 b c) (first25 b c d) :=
  first_checked b c d

def late26 (i : Fin 3) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,15,13,7+i.val] a.val).take 9
def late27 (i : Fin 3) (a b : Fin 2) : List Nat :=
  (step 26 (late26 i a) b.val).take 9
def late28 (i : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 27 (late27 i a b) c.val).take 9
def late29 (i : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 28 (late28 i a b c) d.val).take 8
def late30 (i : Fin 3) (a b c d e : Fin 2) : List Nat :=
  (step 29 (late29 i a b c d) e.val).take 8
def late31 (i : Fin 3) (a b c d e f : Fin 2) : List Nat :=
  (step 30 (late30 i a b c d e) f.val).take 8

def LateProfile (i a c d e f : Nat) (q27 q28 q29 q30 q31 : List Nat) : Prop :=
  i=0 ∧ a=1 ∧ c=1 ∧ d=0 ∧ e=1 ∧
  q27=[14,13,6,4,5,8,8,9,14] ∧
  q28=[9,7,13,8,10,16,17,9,9] ∧
  q29=[17,11,12,9,8,15,7,9] ∧
  q30=[15,4,5,9,18,10,16,9] ∧
  q31=[8,10,9,15,8,10,8,6+f]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (i a c d e f : Nat) (q27 q28 q29 q30 q31 : List Nat) :
    Decidable (LateProfile i a c d e f q27 q28 q29 q30 q31) := by
  unfold LateProfile
  infer_instance

private def LateGate (i : Fin 3) (a b c d e f g : Fin 2) : Prop :=
  (7+i.val+a.val)/10=0 →
  ((late27 i a b).getD 8 0+c.val)/10=1 →
  ((late28 i a b c).getD 8 0+d.val)/10=0 →
  ((late29 i a b c d).getD 7 0+e.val)/10=1 →
  ((late31 i a b c d e f).getD 7 0+g.val)/10=0 →
  LateProfile i.val a.val c.val d.val e.val f.val
    (late27 i a b) (late28 i a b c) (late29 i a b c d)
    (late30 i a b c d e) (late31 i a b c d e f)

private noncomputable instance (i : Fin 3) (a b c d e f g : Fin 2) :
    Decidable (LateGate i a b c d e f g) := by
  unfold LateGate
  infer_instance

private theorem late_zero : ∀ a b c d e f g : Fin 2,
    LateGate 0 a b c d e f g := by decide +kernel
private theorem late_one : ∀ a b c d e f g : Fin 2,
    LateGate 1 a b c d e f g := by decide +kernel
private theorem late_two : ∀ a b c d e f g : Fin 2,
    LateGate 2 a b c d e f g := by decide +kernel

theorem late_certificate (i : Fin 3) (a b c d e f g : Fin 2)
    (gate25 : (7+i.val+a.val)/10=0)
    (gate27 : ((late27 i a b).getD 8 0+c.val)/10=1)
    (gate28 : ((late28 i a b c).getD 8 0+d.val)/10=0)
    (gate29 : ((late29 i a b c d).getD 7 0+e.val)/10=1)
    (gate31 : ((late31 i a b c d e f).getD 7 0+g.val)/10=0) :
    LateProfile i.val a.val c.val d.val e.val f.val
      (late27 i a b) (late28 i a b c) (late29 i a b c d)
      (late30 i a b c d e) (late31 i a b c d e f) := by
  have choices : i=(0 : Fin 3) ∨ i=(1 : Fin 3) ∨ i=(2 : Fin 3) := by
    have bound := i.isLt
    simp only [Fin.ext_iff]
    omega
  rcases choices with rfl | rfl | rfl
  · exact late_zero a b c d e f g gate25 gate27 gate28 gate29 gate31
  · exact late_one a b c d e f g gate25 gate27 gate28 gate29 gate31
  · exact late_two a b c d e f g gate25 gate27 gate28 gate29 gate31

theorem seven_zero_local_control :
    (late27 0 0 0).getD 8 0=13 ∧
    (late28 0 0 0 0).getD 8 0=6 ∧
    (late29 0 0 0 0 0).getD 7 0=16 ∧
    (late31 0 0 0 0 0 0 0).getD 7 0=10 := by
  decide +kernel

theorem low21 (l : Fin 2) :
    (norm [9,5,13,8,14,16,8,9,13,9] l.val).2=1 := by
  have choices : l=(0 : Fin 2) ∨ l=(1 : Fin 2) := by
    have bound := l.isLt
    simp only [Fin.ext_iff]
    omega
  rcases choices with rfl | rfl <;> decide +kernel

theorem low22 (l : Fin 2) :
    (norm [18,11,6,18,9,13,18,9,6,9] l.val).2=0 := by
  have choices : l=(0 : Fin 2) ∨ l=(1 : Fin 2) := by
    have bound := l.isLt
    simp only [Fin.ext_iff]
    omega
  rcases choices with rfl | rfl <;> decide +kernel

#print axioms first_certificate
#print axioms late_certificate
#print axioms seven_zero_local_control
#print axioms low21
#print axioms low22
end W20ScalarT240.Terminal13NineTenReturn
