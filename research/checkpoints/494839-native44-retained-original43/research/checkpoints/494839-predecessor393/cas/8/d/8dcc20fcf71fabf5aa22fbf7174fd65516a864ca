import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13NineNineReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_values : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

def first22 (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,13,6] a.val).take 10
def first23 (a b : Fin 2) : List Nat :=
  (step 22 (first22 a) b.val).take 10
def first24 (a b c : Fin 2) : List Nat :=
  (step 23 (first23 a b) c.val).take 10
def first25 (a b c d : Fin 2) : List Nat :=
  (step 24 (first24 a b c) d.val).take 9

def FirstProfile (a c : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  q22=[18,11,6,18,9,13,18,9,6,13+a] ∧
  q23=[16,11,8,15,9,4,13,8,16,10+a] ∧
  q24=[14,3,18,10,9,10,6,18,13,1+2*a+c] ∧
  q25=[8,12,10,1,1,7,15,13,5+2*a+c]

private noncomputable instance (a c : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (FirstProfile a c q22 q23 q24 q25) := by
  unfold FirstProfile
  infer_instance

private theorem first_checked : ∀ a b c d : Fin 2,
    FirstProfile a.val c.val (first22 a) (first23 a b)
      (first24 a b c) (first25 a b c d) := by
  decide +kernel

theorem first_certificate (a b c d : Fin 2) :
    FirstProfile a.val c.val (first22 a) (first23 a b)
      (first24 a b c) (first25 a b c d) :=
  first_checked a b c d

def nine30 : List Nat :=
  (step 29 [17,11,12,9,8,15,7,9] 1).take 8
def nine31 (f : Fin 2) : List Nat :=
  (step 30 nine30 f.val).take 8

theorem nine_certificate (f : Fin 2) :
    nine30=[15,4,5,9,18,10,16,9] ∧
    nine31 f=[8,10,9,15,8,10,8,6+f.val] := by
  rcases bit_values f with rfl | rfl <;> decide +kernel

def late26 (i a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,15,13,5+i.val] a.val).take 9
def late27 (i a b : Fin 2) : List Nat :=
  (step 26 (late26 i a) b.val).take 9
def late28 (i a b c : Fin 2) : List Nat :=
  (step 27 (late27 i a b) c.val).take 9
def late29 (i a b c d : Fin 2) : List Nat :=
  (step 28 (late28 i a b c) d.val).take 8
def late30 (i a b c d e : Fin 2) : List Nat :=
  (step 29 (late29 i a b c d) e.val).take 8
def late31 (i a b c d e f : Fin 2) : List Nat :=
  (step 30 (late30 i a b c d e) f.val).take 8

def TailRows (v w r u t : Nat) (q27 q28 q29 q30 q31 : List Nat) : Prop :=
  q27=[14,13,6,4,5,8,8,9,v] ∧
  q28=[9,7,13,8,10,16,17,9,w] ∧
  q29=[17,11,12,9,8,15,7,r] ∧
  q30=[15,4,5,9,18,10,16,u] ∧
  q31=[8,10,9,15,8,10,8,t]

private noncomputable instance (v w r u t : Nat) (q27 q28 q29 q30 q31 : List Nat) :
    Decidable (TailRows v w r u t q27 q28 q29 q30 q31) := by
  unfold TailRows
  infer_instance

def LateProfile (i a c d e f g : Nat) (q27 q28 q29 q30 q31 : List Nat) : Prop :=
  (i=0 ∧ a=0 ∧ c=1 ∧ d=0 ∧ e=1 ∧
    TailRows 9 9 9 9 (6+f) q27 q28 q29 q30 q31) ∨
  (i=0 ∧ a=1 ∧ c=0 ∧
    TailRows 10 0 10 e (7+e) q27 q28 q29 q30 q31) ∨
  (i=0 ∧ a=1 ∧ c=1 ∧ e=0 ∧ g=0 ∧
    TailRows 10 1 11 2 9 q27 q28 q29 q30 q31) ∨
  (i=1 ∧ a=1 ∧ c=0 ∧ e=1 ∧
    TailRows 12 4 14 9 (6+f) q27 q28 q29 q30 q31) ∨
  (i=1 ∧ a=1 ∧ c=1 ∧ e+g≤1 ∧
    TailRows 12 5 15 (10+e) (8+e) q27 q28 q29 q30 q31)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (i a c d e f g : Nat)
    (q27 q28 q29 q30 q31 : List Nat) :
    Decidable (LateProfile i a c d e f g q27 q28 q29 q30 q31) := by
  unfold LateProfile
  infer_instance

private def LateGate (i a b c d e f g : Fin 2) : Prop :=
  (5+i.val+a.val)/10=0 →
  ((late27 i a b).getD 8 0+c.val)/10=1 →
  ((late28 i a b c).getD 8 0+d.val)/10=0 →
  ((late29 i a b c d).getD 7 0+e.val)/10=1 →
  ((late31 i a b c d e f).getD 7 0+g.val)/10=0 →
  LateProfile i.val a.val c.val d.val e.val f.val g.val
    (late27 i a b) (late28 i a b c) (late29 i a b c d)
    (late30 i a b c d e) (late31 i a b c d e f)

set_option synthInstance.maxSize 8192 in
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

theorem late_certificate (i a b c d e f g : Fin 2)
    (gate25 : (5+i.val+a.val)/10=0)
    (gate27 : ((late27 i a b).getD 8 0+c.val)/10=1)
    (gate28 : ((late28 i a b c).getD 8 0+d.val)/10=0)
    (gate29 : ((late29 i a b c d).getD 7 0+e.val)/10=1)
    (gate31 : ((late31 i a b c d e f).getD 7 0+g.val)/10=0) :
    LateProfile i.val a.val c.val d.val e.val f.val g.val
      (late27 i a b) (late28 i a b c) (late29 i a b c d)
      (late30 i a b c d e) (late31 i a b c d e f) := by
  rcases bit_values i with rfl | rfl <;> rcases bit_values a with rfl | rfl
  · exact late00 b c d e f g gate25 gate27 gate28 gate29 gate31
  · exact late01 b c d e f g gate25 gate27 gate28 gate29 gate31
  · exact late10 b c d e f g gate25 gate27 gate28 gate29 gate31
  · exact late11 b c d e f g gate25 gate27 gate28 gate29 gate31

theorem late_ports (i a c d e f g : Nat) (q27 q28 q29 q30 q31 : List Nat)
    (p : LateProfile i a c d e f g q27 q28 q29 q30 q31)
    (no_nine : q29=[17,11,12,9,8,15,7,9] → e=1 → False) :
    a=1 ∧ (q29.getD 7 0=10 ∨ q29.getD 7 0=11 ∨
      q29.getD 7 0=14 ∨ q29.getD 7 0=15) := by
  rcases p with one | two | three | four | five
  · exact False.elim (no_nine one.2.2.2.2.2.2.2.1 one.2.2.2.2.1)
  · exact ⟨two.2.1,Or.inl (by rw [two.2.2.2.2.2.1]; rfl)⟩
  · exact ⟨three.2.1,Or.inr (Or.inl (by rw [three.2.2.2.2.2.2.2.1]; rfl))⟩
  · exact ⟨four.2.1,Or.inr (Or.inr (Or.inl (by rw [four.2.2.2.2.2.2.1]; rfl)))⟩
  · exact ⟨five.2.1,Or.inr (Or.inr (Or.inr (by rw [five.2.2.2.2.2.2.1]; rfl)))⟩

#print axioms first_certificate
#print axioms nine_certificate
#print axioms late_certificate
#print axioms late_ports
end W20ScalarT240.Terminal13NineNineReturn
