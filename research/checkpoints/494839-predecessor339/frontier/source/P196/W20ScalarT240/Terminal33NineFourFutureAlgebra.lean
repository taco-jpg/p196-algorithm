import P196.W20ScalarT240.Terminal41HighFourthFutureAlgebra

namespace W20ScalarT240.Terminal33NineFourFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (a : Fin 2) : List Nat :=
  (step 33 [10,1,2,11,9,4] a.val).take 6
def row35 (a b : Fin 2) : List Nat :=
  (step 34 (row34 a) b.val).take 6
def row36 (a b c : Fin 2) : List Nat :=
  (step 35 (row35 a b) c.val).take 6
def row37 (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 a b c) d.val).take 5
def row38 (a b c d e : Fin 2) : List Nat :=
  (step 37 (row37 a b c d) e.val).take 5
def row39 (a b c d e f : Fin 2) : List Nat :=
  (step 38 (row38 a b c d e) f.val).take 5
def row40 (a b c d e f g : Fin 2) : List Nat :=
  (step 39 (row39 a b c d e f) g.val).take 5
def row41 (a b c d e f g h : Fin 2) : List Nat :=
  (step 40 (row40 a b c d e f g) h.val).take 4

def Profile (a b c d e g h j : Nat)
    (q34 q35 q36 q37 q38 q39 q40 q41 : List Nat) : Prop :=
  a=0 ∧ b=1 ∧ c=0 ∧
  q34=[1,3,5,2,9,9] ∧ q35=[6,4,8,7,12,9] ∧ q36=[13,8,16,15,4,9] ∧
  ((d=0 ∧ e=0 ∧ g=0 ∧
    q37=[12,15,13,10,13] ∧ q38=[6,12,8,2,7] ∧
    q39=[10,9,11,10,9] ∧ q40=[2,0,4,1,9] ∧ q41=[2,4,5,10+h]) ∨
   (d=1 ∧ e=1 ∧ g=1 ∧ j=1 ∧
    q37=[12,15,13,10,14] ∧ q38=[6,12,8,2,10] ∧
    q39=[10,9,11,10,3] ∧ q40=[2,0,4,1,8] ∧ q41=[2,4,5,9]))

private def Gate (a b c d e f g h j : Fin 2) : Prop :=
  ((row34 a).getD 5 0+b.val)/10=1 →
  ((row35 a b).getD 5 0+c.val)/10=0 →
  (row41 a b c d e f g h).take 3=[2,4,5] →
  ((row41 a b c d e f g h).getD 3 0+j.val)/10=1 →
  Profile a.val b.val c.val d.val e.val g.val h.val j.val
    (row34 a) (row35 a b) (row36 a b c) (row37 a b c d)
    (row38 a b c d e) (row39 a b c d e f) (row40 a b c d e f g)
    (row41 a b c d e f g h)

private noncomputable instance (a b c d e f g h j : Fin 2) :
    Decidable (Gate a b c d e f g h j) := by
  unfold Gate Profile
  infer_instance

private theorem cell_0000 : ∀ e f g h j : Fin 2,
    Gate 0 0 0 0 e f g h j := by decide +kernel

private theorem cell_0001 : ∀ e f g h j : Fin 2,
    Gate 0 0 0 1 e f g h j := by decide +kernel

private theorem cell_0010 : ∀ e f g h j : Fin 2,
    Gate 0 0 1 0 e f g h j := by decide +kernel

private theorem cell_0011 : ∀ e f g h j : Fin 2,
    Gate 0 0 1 1 e f g h j := by decide +kernel

private theorem cell_0100 : ∀ e f g h j : Fin 2,
    Gate 0 1 0 0 e f g h j := by decide +kernel

private theorem cell_0101 : ∀ e f g h j : Fin 2,
    Gate 0 1 0 1 e f g h j := by decide +kernel

private theorem cell_0110 : ∀ e f g h j : Fin 2,
    Gate 0 1 1 0 e f g h j := by decide +kernel

private theorem cell_0111 : ∀ e f g h j : Fin 2,
    Gate 0 1 1 1 e f g h j := by decide +kernel

private theorem cell_1000 : ∀ e f g h j : Fin 2,
    Gate 1 0 0 0 e f g h j := by decide +kernel

private theorem cell_1001 : ∀ e f g h j : Fin 2,
    Gate 1 0 0 1 e f g h j := by decide +kernel

private theorem cell_1010 : ∀ e f g h j : Fin 2,
    Gate 1 0 1 0 e f g h j := by decide +kernel

private theorem cell_1011 : ∀ e f g h j : Fin 2,
    Gate 1 0 1 1 e f g h j := by decide +kernel

private theorem cell_1100 : ∀ e f g h j : Fin 2,
    Gate 1 1 0 0 e f g h j := by decide +kernel

private theorem cell_1101 : ∀ e f g h j : Fin 2,
    Gate 1 1 0 1 e f g h j := by decide +kernel

private theorem cell_1110 : ∀ e f g h j : Fin 2,
    Gate 1 1 1 0 e f g h j := by decide +kernel

private theorem cell_1111 : ∀ e f g h j : Fin 2,
    Gate 1 1 1 1 e f g h j := by decide +kernel

private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

theorem certificate (a b c d e f g h j : Fin 2)
    (cut34 : ((row34 a).getD 5 0+b.val)/10=1)
    (cut35 : ((row35 a b).getD 5 0+c.val)/10=0)
    (prefix41 : (row41 a b c d e f g h).take 3=[2,4,5])
    (cut41 : ((row41 a b c d e f g h).getD 3 0+j.val)/10=1) :
    Profile a.val b.val c.val d.val e.val g.val h.val j.val
      (row34 a) (row35 a b) (row36 a b c) (row37 a b c d)
      (row38 a b c d e) (row39 a b c d e f) (row40 a b c d e f g)
      (row41 a b c d e f g h) := by
  rcases bits2 a with rfl | rfl <;>
    rcases bits2 b with rfl | rfl <;>
    rcases bits2 c with rfl | rfl <;>
    rcases bits2 d with rfl | rfl
  · exact cell_0000 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0001 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0010 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0011 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0100 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0101 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0110 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_0111 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1000 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1001 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1010 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1011 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1100 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1101 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1110 e f g h j cut34 cut35 prefix41 cut41
  · exact cell_1111 e f g h j cut34 cut35 prefix41 cut41

theorem low36_exit (l : Nat) (hl : l≤1) :
    (norm [13,8,16,15,4,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low39_exit (l : Nat) (hl : l≤1) :
    (norm [10,9,11,10,9] l).2=1 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem low40_exit (l : Nat) (hl : l≤1) :
    (norm [2,0,4,1,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem ten_inlet (a c y x : Nat)
    (p : Terminal41HighFourthFuture.Port 10 a c y x) : a=0 := by
  simp only [Terminal41HighFourthFuture.Port,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at p
  omega

theorem eleven_zero (c y x : Nat)
    (p : Terminal41HighFourthFuture.Port 11 0 c y x) : c=1 ∧ y=4 ∧ x=2 := by
  simp only [Terminal41HighFourthFuture.Port,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at p
  omega

#print axioms certificate
#print axioms low36_exit
#print axioms low39_exit
#print axioms low40_exit
#print axioms ten_inlet
#print axioms eleven_zero
end W20ScalarT240.Terminal33NineFourFuture
