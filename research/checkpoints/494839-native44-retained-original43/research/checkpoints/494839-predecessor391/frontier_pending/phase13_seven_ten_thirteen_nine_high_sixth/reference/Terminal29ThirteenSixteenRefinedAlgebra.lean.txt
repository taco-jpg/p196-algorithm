import P196.W20ScalarT240.Terminal29FourthAlgebra

namespace W20ScalarT240.Terminal29ThirteenSixteenRefined
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem old_thirteen_ports (a c h : Nat) (q35 q36 q37 : List Nat)
    (p : Terminal33TripleFuture.TailProfile 1 1 13 a c h q35 q36 q37) :
    a=0 ∧ c=1 ∧ h=1 := by
  rcases p with p | p | p | p | p | p
  · have bad:=p.1; omega
  · have bad:=p.1; omega
  · have bad:=p.1; omega
  · rcases p.2.2.2.1 with z | z <;> omega
  · have selected:=p.2.2.2.1
    have aa : a=0 := by rcases selected with z | z <;> omega
    exact ⟨aa,p.2.1,p.2.2.1⟩
  · have bad:=p.2.2.2.1; omega

def row34 (x a : Nat) : List Nat := (step 33 [10,7,13,x] a).take 4
def row35 (x a b : Nat) : List Nat := (step 34 (row34 x a) b).take 4
def row36 (x a b c : Nat) : List Nat := (step 35 (row35 x a b) c).take 4
def row37 (x a b c d : Nat) : List Nat := (step 36 (row36 x a b c) d).take 3

def FourGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((row35 x.val a.val b.val).getD 3 0+c.val)/10=1 →
  (row37 x.val a.val b.val c.val d.val).getD 2 0=13 →
  ((x.val=2 ∧ a.val=1) ∨ (x.val=7 ∧ a.val=0)) ∧ c.val=1 ∧
    row35 x.val a.val b.val=[6,8,13,12] ∧
    row36 x.val a.val b.val c.val=[13,17,7,6] ∧
    row37 x.val a.val b.val c.val d.val=[12,15,13]

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (FourGate x a b c d) := by
  unfold FourGate
  infer_instance

private theorem four_0 : ∀ a b c d : Fin 2, FourGate 0 a b c d := by
  decide +kernel

private theorem four_1 : ∀ a b c d : Fin 2, FourGate 1 a b c d := by
  decide +kernel

private theorem four_2 : ∀ a b c d : Fin 2, FourGate 2 a b c d := by
  decide +kernel

private theorem four_3 : ∀ a b c d : Fin 2, FourGate 3 a b c d := by
  decide +kernel

private theorem four_4 : ∀ a b c d : Fin 2, FourGate 4 a b c d := by
  decide +kernel

private theorem four_5 : ∀ a b c d : Fin 2, FourGate 5 a b c d := by
  decide +kernel

private theorem four_6 : ∀ a b c d : Fin 2, FourGate 6 a b c d := by
  decide +kernel

private theorem four_7 : ∀ a b c d : Fin 2, FourGate 7 a b c d := by
  decide +kernel

private theorem four_8 : ∀ a b c d : Fin 2, FourGate 8 a b c d := by
  decide +kernel

private theorem four_9 : ∀ a b c d : Fin 2, FourGate 9 a b c d := by
  decide +kernel

private theorem four_10 : ∀ a b c d : Fin 2, FourGate 10 a b c d := by
  decide +kernel

private theorem four_11 : ∀ a b c d : Fin 2, FourGate 11 a b c d := by
  decide +kernel

private theorem four_12 : ∀ a b c d : Fin 2, FourGate 12 a b c d := by
  decide +kernel

private theorem four_13 : ∀ a b c d : Fin 2, FourGate 13 a b c d := by
  decide +kernel

private theorem four_14 : ∀ a b c d : Fin 2, FourGate 14 a b c d := by
  decide +kernel

private theorem four_15 : ∀ a b c d : Fin 2, FourGate 15 a b c d := by
  decide +kernel

private theorem four_16 : ∀ a b c d : Fin 2, FourGate 16 a b c d := by
  decide +kernel

private theorem four_17 : ∀ a b c d : Fin 2, FourGate 17 a b c d := by
  decide +kernel

private theorem four_18 : ∀ a b c d : Fin 2, FourGate 18 a b c d := by
  decide +kernel

theorem four_certificate (x : Fin 19) (a b c d : Fin 2) : FourGate x a b c d := by
  rcases x with ⟨x,hx⟩
  have cases_x : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  rcases cases_x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact four_0 a b c d
  · exact four_1 a b c d
  · exact four_2 a b c d
  · exact four_3 a b c d
  · exact four_4 a b c d
  · exact four_5 a b c d
  · exact four_6 a b c d
  · exact four_7 a b c d
  · exact four_8 a b c d
  · exact four_9 a b c d
  · exact four_10 a b c d
  · exact four_11 a b c d
  · exact four_12 a b c d
  · exact four_13 a b c d
  · exact four_14 a b c d
  · exact four_15 a b c d
  · exact four_16 a b c d
  · exact four_17 a b c d
  · exact four_18 a b c d

def low32 (v c : Nat) : List Nat := (step 31 [8,10,12,13,v] c).take 5
def low33 (v c d : Nat) : List Nat := (step 32 (low32 v c) d).take 4

theorem low_certificate : ∀ v : Fin 19, ∀ c d : Fin 2,
    (v.val+c.val)/10=0 → 8≤(low33 v.val c.val d.val).getD 3 0 := by
  decide +kernel

theorem sixteen_ports : ∀ a b c d : Fin 2,
    Terminal33TripleFuture.ThirdCover 1 1
      ((Terminal29Fourth.row33 1 16 a b c d).getD 2 0) →
    (((Terminal29Fourth.row33 1 16 a b c d).getD 2 0=12 ∧ a.val=0 ∧ c.val=1) ∨
     ((Terminal29Fourth.row33 1 16 a b c d).getD 2 0=13 ∧ a.val=1 ∧ c.val=0)) := by
  unfold Terminal33TripleFuture.ThirdCover
  decide +kernel

theorem sixteen_rows : ∀ b : Fin 2,
    Terminal29Fourth.row31 1 16 1 b=[8,10,12,13] := by
  decide +kernel

#print axioms old_thirteen_ports
#print axioms four_certificate
#print axioms low_certificate
#print axioms sixteen_ports
#print axioms sixteen_rows
end W20ScalarT240.Terminal29ThirteenSixteenRefined
