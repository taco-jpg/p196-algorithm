import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13HighThirteenTransport
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! The four initial bits are the independent cut6 inlets at phases13..16.
The moving phase16 crops six observed cells to five. -/
def row14 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,13,z.val] a.val).take 6
def row15 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (row14 z a) b.val).take 6
def row16 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 z a b) c.val).take 6
def row17 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 z a b c) d.val).take 5

def EarlyProfile (z a b c d : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  c=0 ∧ d=0 ∧ q15=[8,11,6,11,14,9] ∧
  q16=[17,2,14,3,9,9] ∧ q17=[10,7,8,12,18] ∧
  ((z=1 ∧ a=0 ∧ q14=[17,12,12,17,6,3]) ∨
   (z=5 ∧ a=1 ∧ q14=[17,12,12,17,6,12]))

private instance (z a b c d : Nat) (q14 q15 q16 q17 : List Nat) :
    Decidable (EarlyProfile z a b c d q14 q15 q16 q17) := by
  unfold EarlyProfile
  infer_instance

private def EarlyGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  ((row15 z a b).getD 5 0+c.val)/10=0 →
  ((row16 z a b c).getD 5 0+d.val)/10=0 →
  EarlyProfile z.val a.val b.val c.val d.val
    (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d)

private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (EarlyGate z a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_gate : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    EarlyGate z a b c d := by
  decide +kernel

theorem early_certificate (z : Fin 19) (a b c d : Fin 2)
    (cut13 : (z.val+a.val)/10=0)
    (cut15 : ((row15 z a b).getD 5 0+c.val)/10=0)
    (cut16 : ((row16 z a b c).getD 5 0+d.val)/10=0) :
    EarlyProfile z.val a.val b.val c.val d.val
      (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d) := by
  exact early_gate z a b c d cut13 cut15 cut16

/-! These are fresh cut5 inlets at phases17..20. The final bit below is
the phase21 cut4 inlet, after the moving phase20 crop from five cells to four. -/
def row18 (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,12,18] a.val).take 5
def row19 (a b : Fin 2) : List Nat :=
  (step 18 (row18 a) b.val).take 5
def row20 (a b c : Fin 2) : List Nat :=
  (step 19 (row19 a b) c.val).take 5
def row21 (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 a b c) d.val).take 4

theorem seventeen_eighteen_third : ∀ a b c d : Fin 2,
    (row21 a b c d).take 3=[9,5,18] := by
  decide +kernel

def LateProfile (a b c d e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  a=1 ∧ c=1 ∧ e=0 ∧
  q18=[1,15,17,5,18] ∧ q19=[6,7,14,13,14] ∧
  q20=[12,15,9,8,10] ∧ q21=[9,5,18,9]

private instance (a b c d e : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (LateProfile a b c d e q18 q19 q20 q21) := by
  unfold LateProfile
  infer_instance

private def LateGate (a b c d e : Fin 2) : Prop :=
  ((row21 a b c d).getD 3 0+e.val)/10=0 →
  LateProfile a.val b.val c.val d.val e.val
    (row18 a) (row19 a b) (row20 a b c) (row21 a b c d)

private noncomputable instance (a b c d e : Fin 2) :
    Decidable (LateGate a b c d e) := by
  unfold LateGate
  infer_instance

private theorem late_gate : ∀ a b c d e : Fin 2,
    LateGate a b c d e := by
  decide +kernel

theorem late_certificate (a b c d e : Fin 2)
    (cut21 : ((row21 a b c d).getD 3 0+e.val)/10=0) :
    LateProfile a.val b.val c.val d.val e.val
      (row18 a) (row19 a b) (row20 a b c) (row21 a b c d) := by
  exact late_gate a b c d e cut21

/-! The phase22 and23 cut4 inlets remain distinct. Their values contribute
independently to the phase24 fourth coefficient. -/
def final22 : List Nat := (step 21 [9,5,18,9] 0).take 4
def final23 (b : Fin 2) : List Nat := (step 22 final22 b.val).take 4
def final24 (b c : Fin 2) : List Nat := (step 23 (final23 b) c.val).take 4

theorem final_rows : ∀ b c : Fin 2,
    final22=[18,11,16,9] ∧ final23 b=[16,11,9,6+b.val] ∧
    final24 b c=[14,3,9,13+2*b.val+c.val] := by
  decide +kernel

theorem final_no_zero_cut24 (b c e : Fin 2)
    (cut24 : ((final24 b c).getD 3 0+e.val)/10=0) : False := by
  rw [(final_rows b c).2.2] at cut24
  change (13+2*b.val+c.val+e.val)/10=0 at cut24
  omega

#print axioms early_certificate
#print axioms seventeen_eighteen_third
#print axioms late_certificate
#print axioms final_rows
#print axioms final_no_zero_cut24
end W20ScalarT240.Terminal13HighThirteenTransport
