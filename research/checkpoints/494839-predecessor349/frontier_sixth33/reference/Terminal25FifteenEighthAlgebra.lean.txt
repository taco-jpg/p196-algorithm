import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25FifteenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def early26 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,15,x.val] a.val).take 8
def early27 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 26 (early26 x a) b.val).take 8
def early28 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 27 (early27 x a b) c.val).take 8
def early29 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 28 (early28 x a b c) d.val).take 7

def EarlyProfile (x a c d e : Nat) (q27 q28 q29 : List Nat) : Prop :=
  ((((x=13 ∧ a=0) ∨ (x=17 ∧ a=1)) ∧ c=1 ∧
      q27=[14,13,6,4,5,8,8,9] ∧ q28=[9,7,13,8,10,16,17,9] ∧
      q29=[17,11,12,9,8,15,7+d]) ∨
   (((x=13 ∧ a=1) ∨ (x=18 ∧ a=0)) ∧
      q27=[14,13,6,4,5,8,8,10] ∧ q28=[9,7,13,8,10,16,17,c] ∧
      q29=[17,11,12,9,8,15,8+c] ∧ (c=1 → e=0)))

private def EarlyGate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((early27 x a b).getD 7 0+c.val)/10=1 →
  ((early29 x a b c d).getD 6 0+e.val)/10=0 →
  EarlyProfile x.val a.val c.val d.val e.val
    (early27 x a b) (early28 x a b c) (early29 x a b c d)

private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (EarlyGate x a b c d e) := by
  unfold EarlyGate EarlyProfile
  infer_instance

private theorem early_00 : ∀ a b c d e : Fin 2,
    EarlyGate 0 a b c d e := by
  decide +kernel

private theorem early_01 : ∀ a b c d e : Fin 2,
    EarlyGate 1 a b c d e := by
  decide +kernel

private theorem early_02 : ∀ a b c d e : Fin 2,
    EarlyGate 2 a b c d e := by
  decide +kernel

private theorem early_03 : ∀ a b c d e : Fin 2,
    EarlyGate 3 a b c d e := by
  decide +kernel

private theorem early_04 : ∀ a b c d e : Fin 2,
    EarlyGate 4 a b c d e := by
  decide +kernel

private theorem early_05 : ∀ a b c d e : Fin 2,
    EarlyGate 5 a b c d e := by
  decide +kernel

private theorem early_06 : ∀ a b c d e : Fin 2,
    EarlyGate 6 a b c d e := by
  decide +kernel

private theorem early_07 : ∀ a b c d e : Fin 2,
    EarlyGate 7 a b c d e := by
  decide +kernel

private theorem early_08 : ∀ a b c d e : Fin 2,
    EarlyGate 8 a b c d e := by
  decide +kernel

private theorem early_09 : ∀ a b c d e : Fin 2,
    EarlyGate 9 a b c d e := by
  decide +kernel

private theorem early_10 : ∀ a b c d e : Fin 2,
    EarlyGate 10 a b c d e := by
  decide +kernel

private theorem early_11 : ∀ a b c d e : Fin 2,
    EarlyGate 11 a b c d e := by
  decide +kernel

private theorem early_12 : ∀ a b c d e : Fin 2,
    EarlyGate 12 a b c d e := by
  decide +kernel

private theorem early_13 : ∀ a b c d e : Fin 2,
    EarlyGate 13 a b c d e := by
  decide +kernel

private theorem early_14 : ∀ a b c d e : Fin 2,
    EarlyGate 14 a b c d e := by
  decide +kernel

private theorem early_15 : ∀ a b c d e : Fin 2,
    EarlyGate 15 a b c d e := by
  decide +kernel

private theorem early_16 : ∀ a b c d e : Fin 2,
    EarlyGate 16 a b c d e := by
  decide +kernel

private theorem early_17 : ∀ a b c d e : Fin 2,
    EarlyGate 17 a b c d e := by
  decide +kernel

private theorem early_18 : ∀ a b c d e : Fin 2,
    EarlyGate 18 a b c d e := by
  decide +kernel

private theorem values19 : ∀ x : Fin 19,
    x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  decide +kernel

theorem early_certificate (x : Fin 19) (a b c d e : Fin 2)
    (gate25 : (x.val+a.val)/10=1)
    (gate27 : ((early27 x a b).getD 7 0+c.val)/10=1)
    (gate29 : ((early29 x a b c d).getD 6 0+e.val)/10=0) :
    EarlyProfile x.val a.val c.val d.val e.val
      (early27 x a b) (early28 x a b c) (early29 x a b c d) := by
  rcases values19 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early_00 a b c d e gate25 gate27 gate29
  · exact early_01 a b c d e gate25 gate27 gate29
  · exact early_02 a b c d e gate25 gate27 gate29
  · exact early_03 a b c d e gate25 gate27 gate29
  · exact early_04 a b c d e gate25 gate27 gate29
  · exact early_05 a b c d e gate25 gate27 gate29
  · exact early_06 a b c d e gate25 gate27 gate29
  · exact early_07 a b c d e gate25 gate27 gate29
  · exact early_08 a b c d e gate25 gate27 gate29
  · exact early_09 a b c d e gate25 gate27 gate29
  · exact early_10 a b c d e gate25 gate27 gate29
  · exact early_11 a b c d e gate25 gate27 gate29
  · exact early_12 a b c d e gate25 gate27 gate29
  · exact early_13 a b c d e gate25 gate27 gate29
  · exact early_14 a b c d e gate25 gate27 gate29
  · exact early_15 a b c d e gate25 gate27 gate29
  · exact early_16 a b c d e gate25 gate27 gate29
  · exact early_17 a b c d e gate25 gate27 gate29
  · exact early_18 a b c d e gate25 gate27 gate29

def late30 (y : Fin 3) (e : Fin 2) : List Nat :=
  (step 29 [17,11,12,9,8,15,7+y.val] e.val).take 7
def late31 (y : Fin 3) (e f : Fin 2) : List Nat :=
  (step 30 (late30 y e) f.val).take 7
def late32 (y : Fin 3) (e f g : Fin 2) : List Nat :=
  (step 31 (late31 y e f) g.val).take 7
def late33 (y : Fin 3) (e f g h : Fin 2) : List Nat :=
  (step 32 (late32 y e f g) h.val).take 6

def LateProfile (y e g : Nat) (q30 q31 q32 q33 : List Nat) : Prop :=
  y=0 ∧ (e=1 → g=0 ∧
    q30=[15,4,5,9,18,10,16] ∧ q31=[8,10,9,15,8,10,8] ∧
    q32=[18,1,0,11,18,0,17] ∧ q33=[10,1,2,11,9,8])

private def LateGate (y : Fin 3) (e f g h j : Fin 2) : Prop :=
  (7+y.val+e.val)/10=0 →
  ((late31 y e f).getD 6 0+g.val)/10=0 →
  ((late33 y e f g h).getD 5 0+j.val)/10=0 →
  5≤(late33 y e f g h).getD 5 0 →
  (late33 y e f g h).getD 5 0≠9 →
  LateProfile y.val e.val g.val
    (late30 y e) (late31 y e f) (late32 y e f g) (late33 y e f g h)

private noncomputable instance (y e g : Nat) (q30 q31 q32 q33 : List Nat) :
    Decidable (LateProfile y e g q30 q31 q32 q33) := by
  unfold LateProfile
  infer_instance

private noncomputable instance (y : Fin 3) (e f g h j : Fin 2) :
    Decidable (LateGate y e f g h j) := by
  unfold LateGate
  infer_instance

private theorem late_0 : ∀ e f g h j : Fin 2, LateGate 0 e f g h j := by
  decide +kernel
private theorem late_1 : ∀ e f g h j : Fin 2, LateGate 1 e f g h j := by
  decide +kernel
private theorem late_2 : ∀ e f g h j : Fin 2, LateGate 2 e f g h j := by
  decide +kernel
private theorem values3 : ∀ y : Fin 3, y=0 ∨ y=1 ∨ y=2 := by
  decide +kernel

theorem late_certificate (y : Fin 3) (e f g h j : Fin 2)
    (gate29 : (7+y.val+e.val)/10=0)
    (gate31 : ((late31 y e f).getD 6 0+g.val)/10=0)
    (gate33 : ((late33 y e f g h).getD 5 0+j.val)/10=0)
    (lower : 5≤(late33 y e f g h).getD 5 0)
    (not_nine : (late33 y e f g h).getD 5 0≠9) :
    LateProfile y.val e.val g.val
      (late30 y e) (late31 y e f) (late32 y e f g) (late33 y e f g h) := by
  rcases values3 y with rfl | rfl | rfl
  · exact late_0 e f g h j gate29 gate31 gate33 lower not_nine
  · exact late_1 e f g h j gate29 gate31 gate33 lower not_nine
  · exact late_2 e f g h j gate29 gate31 gate33 lower not_nine

theorem low28_exit (l : Nat) (hl : l≤1) :
    (norm [9,7,13,8,10,16,17,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

#print axioms early_certificate
#print axioms late_certificate
#print axioms low28_exit
end W20ScalarT240.Terminal25FifteenEighth
