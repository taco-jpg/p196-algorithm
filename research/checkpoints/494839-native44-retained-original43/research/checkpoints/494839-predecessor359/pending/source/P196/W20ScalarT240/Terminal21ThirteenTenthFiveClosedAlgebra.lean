import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21ThirteenTenthFiveClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def four26 (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,15,13,4] a.val).take 9
def four27 (a b : Fin 2) : List Nat :=
  (step 26 (four26 a) b.val).take 9
def four28 (a b c : Fin 2) : List Nat :=
  (step 27 (four27 a b) c.val).take 9

private def FourGate (a b c d : Fin 2) : Prop :=
  ((four27 a b).getD 8 0+c.val)/10=1 →
  ((four28 a b c).getD 8 0+d.val)/10=0 → False

private noncomputable instance (a b c d : Fin 2) :
    Decidable (FourGate a b c d) := by
  unfold FourGate
  infer_instance

private theorem four_checked : ∀ a b c d : Fin 2, FourGate a b c d := by
  decide +kernel

theorem four_excluded (a b c d : Fin 2)
    (gate27 : ((four27 a b).getD 8 0+c.val)/10=1)
    (gate28 : ((four28 a b c).getD 8 0+d.val)/10=0) : False :=
  four_checked a b c d gate27 gate28

def first22 (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,9,13,5] a.val).take 10
def first23 (a b : Fin 2) : List Nat :=
  (step 22 (first22 a) b.val).take 10
def first24 (a b c : Fin 2) : List Nat :=
  (step 23 (first23 a b) c.val).take 10
def first25 (a b c d : Fin 2) : List Nat :=
  (step 24 (first24 a b c) d.val).take 9

def FirstProfile (a c : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  a=1 ∧ c=1 ∧
  q22=[18,11,6,18,9,13,18,9,6,12] ∧
  q23=[16,11,8,15,9,4,13,8,16,9] ∧
  q24=[14,3,18,10,9,10,6,18,13,0] ∧
  q25=[8,12,10,1,1,7,15,13,4]

set_option synthInstance.maxSize 8192 in
private noncomputable instance (a c : Nat) (q22 q23 q24 q25 : List Nat) :
    Decidable (FirstProfile a c q22 q23 q24 q25) := by
  unfold FirstProfile
  infer_instance

private def FirstGate (a b c d : Fin 2) : Prop :=
  ((first23 a b).getD 9 0+c.val)/10=1 →
  FirstProfile a.val c.val (first22 a) (first23 a b)
    (first24 a b c) (first25 a b c d)

private noncomputable instance (a b c d : Fin 2) :
    Decidable (FirstGate a b c d) := by
  unfold FirstGate
  infer_instance

private theorem first_checked : ∀ a b c d : Fin 2, FirstGate a b c d := by
  decide +kernel

theorem first_certificate (a b c d : Fin 2)
    (gate23 : ((first23 a b).getD 9 0+c.val)/10=1) :
    FirstProfile a.val c.val (first22 a) (first23 a b)
      (first24 a b c) (first25 a b c d) :=
  first_checked a b c d gate23

#print axioms four_excluded
#print axioms first_certificate
end W20ScalarT240.Terminal21ThirteenTenthFiveClosed
