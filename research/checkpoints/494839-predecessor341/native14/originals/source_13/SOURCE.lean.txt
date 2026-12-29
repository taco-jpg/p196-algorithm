import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17ReturnSevenLow19
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (z : Fin 10) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,10,z.val] a.val).take 9
def row23 (z : Fin 10) (a b : Fin 2) : List Nat :=
  (step 22 (row22 z a) b.val).take 9
def row24 (z : Fin 10) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 z a b) c.val).take 9
def row25 (z : Fin 10) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 z a b c) d.val).take 8

def ReturnProfile (c d : Nat) (q23 q24 q25 : List Nat) : Prop :=
  c=0 ∧ d=0 ∧
  q23=[16,11,8,15,9,4,13,9,9] ∧
  q24=[14,3,18,10,9,10,6,9,9] ∧
  q25=[8,12,10,1,1,7,15,18]

private def ReturnGate (z : Fin 10) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  (row25 z a b c d).getD 5 0=7 →
  (row25 z a b c d).getD 6 0≤15 →
  ReturnProfile c.val d.val (row23 z a b) (row24 z a b c) (row25 z a b c d)

private noncomputable instance (z : Fin 10) (a b c d : Fin 2) :
    Decidable (ReturnGate z a b c d) := by
  unfold ReturnGate ReturnProfile
  infer_instance

private theorem return_00 : ∀ a b c d : Fin 2, ReturnGate 0 a b c d := by
  decide +kernel

private theorem return_01 : ∀ a b c d : Fin 2, ReturnGate 1 a b c d := by
  decide +kernel

private theorem return_02 : ∀ a b c d : Fin 2, ReturnGate 2 a b c d := by
  decide +kernel

private theorem return_03 : ∀ a b c d : Fin 2, ReturnGate 3 a b c d := by
  decide +kernel

private theorem return_04 : ∀ a b c d : Fin 2, ReturnGate 4 a b c d := by
  decide +kernel

private theorem return_05 : ∀ a b c d : Fin 2, ReturnGate 5 a b c d := by
  decide +kernel

private theorem return_06 : ∀ a b c d : Fin 2, ReturnGate 6 a b c d := by
  decide +kernel

private theorem return_07 : ∀ a b c d : Fin 2, ReturnGate 7 a b c d := by
  decide +kernel

private theorem return_08 : ∀ a b c d : Fin 2, ReturnGate 8 a b c d := by
  decide +kernel

private theorem return_09 : ∀ a b c d : Fin 2, ReturnGate 9 a b c d := by
  decide +kernel

private theorem values10 : ∀ z : Fin 10,
    z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 := by
  decide +kernel

theorem return_certificate (z : Fin 10) (a b c d : Fin 2)
    (hcut : (z.val+a.val)/10=0)
    (hsix : (row25 z a b c d).getD 5 0=7)
    (hseven : (row25 z a b c d).getD 6 0≤15) :
    ReturnProfile c.val d.val (row23 z a b) (row24 z a b c) (row25 z a b c d) := by
  rcases values10 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact return_00 a b c d hcut hsix hseven
  · exact return_01 a b c d hcut hsix hseven
  · exact return_02 a b c d hcut hsix hseven
  · exact return_03 a b c d hcut hsix hseven
  · exact return_04 a b c d hcut hsix hseven
  · exact return_05 a b c d hcut hsix hseven
  · exact return_06 a b c d hcut hsix hseven
  · exact return_07 a b c d hcut hsix hseven
  · exact return_08 a b c d hcut hsix hseven
  · exact return_09 a b c d hcut hsix hseven

theorem low23_exit (l : Nat) (hl : l≤1) :
    (norm [16,11,8,15,9,4,13,9,9] l).2=1 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem low24_exit (l : Nat) (hl : l≤1) :
    (norm [14,3,18,10,9,10,6,9,9] l).2=0 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

def tail26 : List Nat :=
  (step 25 [8,12,10,1,1,7,15,18] 1).take 8
def tail27 (b : Fin 2) : List Nat :=
  (step 26 tail26 b.val).take 8
def tail28 (b c : Fin 2) : List Nat :=
  (step 27 (tail27 b) c.val).take 8
def tail29 (b c d : Fin 2) : List Nat :=
  (step 28 (tail28 b c) d.val).take 7

private theorem tail_closed : ∀ b c d : Fin 2,
    tail26=[17,5,1,3,2,15,11,18] ∧
    tail27 b=[14,13,6,4,5,8,8,11] ∧
    tail28 b c=[9,7,13,8,10,16,17,2+c.val] ∧
    tail29 b c d=[17,11,12,9,8,15,10+c.val] := by
  decide +kernel

theorem high_tail_certificate (b c d : Fin 2) :
    tail26=[17,5,1,3,2,15,11,18] ∧
    tail27 b=[14,13,6,4,5,8,8,11] ∧
    tail28 b c=[9,7,13,8,10,16,17,2+c.val] ∧
    tail29 b c d=[17,11,12,9,8,15,10+c.val] :=
  tail_closed b c d

#print axioms return_certificate
#print axioms low23_exit
#print axioms low24_exit
#print axioms high_tail_certificate
end W20ScalarT240.Terminal17ReturnSevenLow19
