import P196.W20ScalarT240.Terminal29NineFifthAlgebra

namespace W20ScalarT240.Terminal25TwoSixLowExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

def upper34 (w : Fin 2) (a : Fin 2) : List Nat :=
  (step 33 [10,1,1,10,8+w.val] a.val).take 5
def upper35 (w : Fin 2) (a b : Fin 2) : List Nat :=
  (step 34 (upper34 w a) b.val).take 5
def upper36 (w : Fin 2) (a b c : Fin 2) : List Nat :=
  (step 35 (upper35 w a b) c.val).take 5
def upper37 (w : Fin 2) (a b c d : Fin 2) : List Nat :=
  (step 36 (upper36 w a b c) d.val).take 4

private def UpperGate (w a b c d : Fin 2) : Prop :=
  (8+w.val+a.val)/10=0 →
  ((upper35 w a b).getD 4 0+c.val)/10=0 →
  10≤(upper37 w a b c d).getD 3 0

private noncomputable instance (w a b c d : Fin 2) :
    Decidable (UpperGate w a b c d) := by
  unfold UpperGate
  infer_instance

private theorem upper_zero : ∀ a b c d : Fin 2, UpperGate 0 a b c d := by
  decide +kernel

private theorem upper_one : ∀ a b c d : Fin 2, UpperGate 1 a b c d := by
  decide +kernel

theorem upper_certificate (w a b c d : Fin 2)
    (g33 : (8+w.val+a.val)/10=0)
    (g35 : ((upper35 w a b).getD 4 0+c.val)/10=0) :
    10≤(upper37 w a b c d).getD 3 0 := by
  rcases bits2 w with rfl | rfl
  · exact upper_zero a b c d g33 g35
  · exact upper_one a b c d g33 g35

def entry29 (p : Fin 19) (d : Fin 2) : List Nat :=
  (step 28 [9,7,13,8,10,12,p.val] d.val).take 6
def entry30 (p : Fin 19) (d e : Fin 2) : List Nat :=
  (step 29 (entry29 p d) e.val).take 6

private def EntryGate (p : Fin 19) (d e : Fin 2) : Prop :=
  ((entry29 p d).getD 5 0+e.val)/10=0 →
  (entry30 p d e).take 5=[15,4,5,9,9] ∧ 4≤(entry30 p d e).getD 5 0

private noncomputable instance (p : Fin 19) (d e : Fin 2) :
    Decidable (EntryGate p d e) := by
  unfold EntryGate
  infer_instance

private theorem entry_00 : ∀ d e : Fin 2, EntryGate 0 d e := by
  decide +kernel

private theorem entry_01 : ∀ d e : Fin 2, EntryGate 1 d e := by
  decide +kernel

private theorem entry_02 : ∀ d e : Fin 2, EntryGate 2 d e := by
  decide +kernel

private theorem entry_03 : ∀ d e : Fin 2, EntryGate 3 d e := by
  decide +kernel

private theorem entry_04 : ∀ d e : Fin 2, EntryGate 4 d e := by
  decide +kernel

private theorem entry_05 : ∀ d e : Fin 2, EntryGate 5 d e := by
  decide +kernel

private theorem entry_06 : ∀ d e : Fin 2, EntryGate 6 d e := by
  decide +kernel

private theorem entry_07 : ∀ d e : Fin 2, EntryGate 7 d e := by
  decide +kernel

private theorem entry_08 : ∀ d e : Fin 2, EntryGate 8 d e := by
  decide +kernel

private theorem entry_09 : ∀ d e : Fin 2, EntryGate 9 d e := by
  decide +kernel

private theorem entry_10 : ∀ d e : Fin 2, EntryGate 10 d e := by
  decide +kernel

private theorem entry_11 : ∀ d e : Fin 2, EntryGate 11 d e := by
  decide +kernel

private theorem entry_12 : ∀ d e : Fin 2, EntryGate 12 d e := by
  decide +kernel

private theorem entry_13 : ∀ d e : Fin 2, EntryGate 13 d e := by
  decide +kernel

private theorem entry_14 : ∀ d e : Fin 2, EntryGate 14 d e := by
  decide +kernel

private theorem entry_15 : ∀ d e : Fin 2, EntryGate 15 d e := by
  decide +kernel

private theorem entry_16 : ∀ d e : Fin 2, EntryGate 16 d e := by
  decide +kernel

private theorem entry_17 : ∀ d e : Fin 2, EntryGate 17 d e := by
  decide +kernel

private theorem entry_18 : ∀ d e : Fin 2, EntryGate 18 d e := by
  decide +kernel

private theorem values19 : ∀ p : Fin 19, p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ p=12 ∨ p=13 ∨ p=14 ∨ p=15 ∨ p=16 ∨ p=17 ∨ p=18 := by
  decide +kernel

theorem entry_certificate (p : Fin 19) (d e : Fin 2)
    (g29 : ((entry29 p d).getD 5 0+e.val)/10=0) :
    (entry30 p d e).take 5=[15,4,5,9,9] ∧ 4≤(entry30 p d e).getD 5 0 := by
  rcases values19 p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry_00 d e g29
  · exact entry_01 d e g29
  · exact entry_02 d e g29
  · exact entry_03 d e g29
  · exact entry_04 d e g29
  · exact entry_05 d e g29
  · exact entry_06 d e g29
  · exact entry_07 d e g29
  · exact entry_08 d e g29
  · exact entry_09 d e g29
  · exact entry_10 d e g29
  · exact entry_11 d e g29
  · exact entry_12 d e g29
  · exact entry_13 d e g29
  · exact entry_14 d e g29
  · exact entry_15 d e g29
  · exact entry_16 d e g29
  · exact entry_17 d e g29
  · exact entry_18 d e g29

def late31 (t : Fin 6) (f : Fin 2) : List Nat :=
  (step 30 [15,4,5,9,9,4+t.val] f.val).take 6
def late32 (t : Fin 6) (f g : Fin 2) : List Nat :=
  (step 31 (late31 t f) g.val).take 6
def late33 (t : Fin 6) (f g h : Fin 2) : List Nat :=
  (step 32 (late32 t f g) h.val).take 5

private def LateGate (t : Fin 6) (f g h : Fin 2) : Prop :=
  (4+t.val+f.val)/10=0 →
  (late33 t f g h).take 4=[10,1,1,10] ∧ 8≤(late33 t f g h).getD 4 0

private noncomputable instance (t : Fin 6) (f g h : Fin 2) :
    Decidable (LateGate t f g h) := by
  unfold LateGate
  infer_instance

private theorem late_0 : ∀ f g h : Fin 2, LateGate 0 f g h := by
  decide +kernel

private theorem late_1 : ∀ f g h : Fin 2, LateGate 1 f g h := by
  decide +kernel

private theorem late_2 : ∀ f g h : Fin 2, LateGate 2 f g h := by
  decide +kernel

private theorem late_3 : ∀ f g h : Fin 2, LateGate 3 f g h := by
  decide +kernel

private theorem late_4 : ∀ f g h : Fin 2, LateGate 4 f g h := by
  decide +kernel

private theorem late_5 : ∀ f g h : Fin 2, LateGate 5 f g h := by
  decide +kernel

private theorem values6 : ∀ t : Fin 6, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by
  decide +kernel

theorem late_certificate (t : Fin 6) (f g h : Fin 2)
    (g30 : (4+t.val+f.val)/10=0) :
    (late33 t f g h).take 4=[10,1,1,10] ∧ 8≤(late33 t f g h).getD 4 0 := by
  rcases values6 t with rfl | rfl | rfl | rfl | rfl | rfl
  · exact late_0 f g h g30
  · exact late_1 f g h g30
  · exact late_2 f g h g30
  · exact late_3 f g h g30
  · exact late_4 f g h g30
  · exact late_5 f g h g30

theorem middle_six_ports (a c p : Nat)
    (selected : Terminal29NineFifth.MiddleSelection 1 a c p) :
    a=1 ∧ c=0 ∧ p=4 := by
  rcases selected with arm | arm | arm | arm | arm <;> omega

theorem middle_six_row (b : Fin 2) :
    Terminal29NineFifth.middle28 1 1 b 0=[9,7,13,8,10,12] := by
  rcases bits2 b with rfl | rfl <;> decide +kernel

#print axioms upper_certificate
#print axioms entry_certificate
#print axioms late_certificate
#print axioms middle_six_ports
#print axioms middle_six_row
end W20ScalarT240.Terminal25TwoSixLowExcluded
