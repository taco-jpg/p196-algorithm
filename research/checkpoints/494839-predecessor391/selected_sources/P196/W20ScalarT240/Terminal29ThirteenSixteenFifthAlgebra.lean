import P196.W20ScalarT240.Terminal29ThirteenSixteenRefinedAlgebra
import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal29ThirteenSixteenFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem old_twelve_ports (a c h : Nat) (q35 q36 q37 : List Nat)
    (p : Terminal33TripleFuture.TailProfile 1 1 12 a c h q35 q36 q37) :
    a=0 ∧ c=1 ∧ h=0 := by
  rcases p with p | p | p | p | p | p
  · have bad:=p.1; omega
  · have bad:=p.1; omega
  · have bad:=p.1; omega
  · have selected:=p.2.2.2.1
    have aa : a=0 := by rcases selected with z | z <;> omega
    exact ⟨aa,p.2.1,p.2.2.1⟩
  · rcases p.2.2.2.1 with z | z <;> omega
  · have bad:=p.2.2.2.1; omega

def row34 (x a : Nat) : List Nat := (step 33 [10,7,12,x] a).take 4
def row35 (x a b : Nat) : List Nat := (step 34 (row34 x a) b).take 4
def row36 (x a b c : Nat) : List Nat := (step 35 (row35 x a b) c).take 4
def row37 (x a b c d : Nat) : List Nat := (step 36 (row36 x a b c) d).take 3

def FourCases (x a b c z : Nat) : Prop :=
  (x=6 ∧ a=1 ∧ c=1 ∧ z=3) ∨
  (x=7 ∧ a=0 ∧ c=0 ∧ z=4) ∨
  (x=8 ∧ a=0 ∧ c=0 ∧ z=8) ∨
  (x=8 ∧ a=0 ∧ c=1 ∧ z=9) ∨
  (x=9 ∧ a=0 ∧ b=1 ∧ c=1 ∧ z=4)

def FourRefined (x a c z : Nat) : Prop :=
  (x=6 ∧ a=1 ∧ c=1 ∧ z=3) ∨
  (x=7 ∧ a=0 ∧ c=0 ∧ z=4) ∨
  (x=8 ∧ a=0 ∧ c=0 ∧ z=8) ∨
  (x=8 ∧ a=0 ∧ c=1 ∧ z=9)

def FourGate (x : Fin 10) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((row35 x.val a.val b.val).getD 3 0+c.val)/10=1 →
  Terminal37TripleFuture.ThirdCover 0
    ((row37 x.val a.val b.val c.val d.val).getD 2 0) →
  FourCases x.val a.val b.val c.val
    ((row37 x.val a.val b.val c.val d.val).getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 10) (a b c d : Fin 2) :
    Decidable (FourGate x a b c d) := by
  unfold FourGate FourCases Terminal37TripleFuture.ThirdCover
  infer_instance

private theorem four_6 : ∀ a b c d : Fin 2, FourGate 6 a b c d := by
  decide +kernel

private theorem four_7 : ∀ a b c d : Fin 2, FourGate 7 a b c d := by
  decide +kernel

private theorem four_8 : ∀ a b c d : Fin 2, FourGate 8 a b c d := by
  decide +kernel

private theorem four_9 : ∀ a b c d : Fin 2, FourGate 9 a b c d := by
  decide +kernel

theorem four_certificate (x : Fin 10) (a b c d : Fin 2) (lower : 6≤x.val) :
    FourGate x a b c d := by
  rcases x with ⟨x,hx⟩
  change 6≤x at lower
  have choices : x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact four_6 a b c d
  · exact four_7 a b c d
  · exact four_8 a b c d
  · exact four_9 a b c d

theorem four_nine_row : row34 9 0=[1,16,4,9] := by
  rfl

theorem four_values (x a c z : Nat) (p : FourRefined x a c z) :
    x=6 ∨ x=7 ∨ x=8 := by
  rcases p with h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)
  · exact Or.inr (Or.inr h.1)

def incoming30 (y a : Nat) : List Nat := (step 29 [17,11,13,16,y] a).take 5
def incoming31 (y a b : Nat) : List Nat := (step 30 (incoming30 y a) b).take 5
def incoming32 (y a b c : Nat) : List Nat := (step 31 (incoming31 y a b) c).take 5
def incoming33 (y a b c d : Nat) : List Nat := (step 32 (incoming32 y a b c) d).take 4

def IncomingCases (y a c x : Nat) : Prop :=
  (((y=2 ∧ a=0) ∨ (y=6 ∧ a=1)) ∧ c=1 ∧ x=6) ∨
  (((y=2 ∧ a=1) ∨ (y=7 ∧ a=0)) ∧ x=7+c)

def IncomingGate (y : Fin 10) (a b c d : Fin 2) : Prop :=
  (y.val+a.val)/10=0 →
  ((incoming31 y.val a.val b.val).getD 4 0+c.val)/10=1 →
  6≤(incoming33 y.val a.val b.val c.val d.val).getD 3 0 ∧
  ((incoming33 y.val a.val b.val c.val d.val).getD 3 0∈[6,7,8] →
    IncomingCases y.val a.val c.val
      ((incoming33 y.val a.val b.val c.val d.val).getD 3 0))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 10) (a b c d : Fin 2) :
    Decidable (IncomingGate y a b c d) := by
  unfold IncomingGate IncomingCases
  infer_instance

private theorem incoming_0 : ∀ a b c d : Fin 2, IncomingGate 0 a b c d := by
  decide +kernel

private theorem incoming_1 : ∀ a b c d : Fin 2, IncomingGate 1 a b c d := by
  decide +kernel

private theorem incoming_2 : ∀ a b c d : Fin 2, IncomingGate 2 a b c d := by
  decide +kernel

private theorem incoming_3 : ∀ a b c d : Fin 2, IncomingGate 3 a b c d := by
  decide +kernel

private theorem incoming_4 : ∀ a b c d : Fin 2, IncomingGate 4 a b c d := by
  decide +kernel

private theorem incoming_5 : ∀ a b c d : Fin 2, IncomingGate 5 a b c d := by
  decide +kernel

private theorem incoming_6 : ∀ a b c d : Fin 2, IncomingGate 6 a b c d := by
  decide +kernel

private theorem incoming_7 : ∀ a b c d : Fin 2, IncomingGate 7 a b c d := by
  decide +kernel

private theorem incoming_8 : ∀ a b c d : Fin 2, IncomingGate 8 a b c d := by
  decide +kernel

private theorem incoming_9 : ∀ a b c d : Fin 2, IncomingGate 9 a b c d := by
  decide +kernel

theorem incoming_certificate (y : Fin 10) (a b c d : Fin 2) :
    IncomingGate y a b c d := by
  rcases y with ⟨y,hy⟩
  have choices : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨
      y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact incoming_0 a b c d
  · exact incoming_1 a b c d
  · exact incoming_2 a b c d
  · exact incoming_3 a b c d
  · exact incoming_4 a b c d
  · exact incoming_5 a b c d
  · exact incoming_6 a b c d
  · exact incoming_7 a b c d
  · exact incoming_8 a b c d
  · exact incoming_9 a b c d

theorem incoming_values (y a c x : Nat) (p : IncomingCases y a c x) :
    y=2 ∨ y=6 ∨ y=7 := by
  rcases p with h | h
  · rcases h.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
  · rcases h.1 with h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inr h.1)

def tail26 (z a : Nat) : List Nat := (step 25 [8,12,14,13,9,z] a).take 6
def tail27 (z a b : Nat) : List Nat := (step 26 (tail26 z a) b).take 6
def tail28 (z a b c : Nat) : List Nat := (step 27 (tail27 z a b) c).take 6
def tail29 (z a b c d : Nat) : List Nat := (step 28 (tail28 z a b c) d).take 5

def TailCases (z a c d y : Nat) : Prop :=
  (z=9 ∧ a=1 ∧ c=0 ∧ y=7) ∨
  (((z=11 ∧ a=1) ∨ (z=16 ∧ a=0)) ∧ c=1 ∧ y=6+d)

def TailGate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((tail27 z.val a.val b.val).getD 5 0+c.val)/10=0 →
  (tail29 z.val a.val b.val c.val d.val).getD 4 0∈[2,6,7] →
  TailCases z.val a.val c.val d.val
    ((tail29 z.val a.val b.val c.val d.val).getD 4 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (TailGate z a b c d) := by
  unfold TailGate TailCases
  infer_instance

private theorem tail_0 : ∀ a b c d : Fin 2, TailGate 0 a b c d := by
  decide +kernel

private theorem tail_1 : ∀ a b c d : Fin 2, TailGate 1 a b c d := by
  decide +kernel

private theorem tail_2 : ∀ a b c d : Fin 2, TailGate 2 a b c d := by
  decide +kernel

private theorem tail_3 : ∀ a b c d : Fin 2, TailGate 3 a b c d := by
  decide +kernel

private theorem tail_4 : ∀ a b c d : Fin 2, TailGate 4 a b c d := by
  decide +kernel

private theorem tail_5 : ∀ a b c d : Fin 2, TailGate 5 a b c d := by
  decide +kernel

private theorem tail_6 : ∀ a b c d : Fin 2, TailGate 6 a b c d := by
  decide +kernel

private theorem tail_7 : ∀ a b c d : Fin 2, TailGate 7 a b c d := by
  decide +kernel

private theorem tail_8 : ∀ a b c d : Fin 2, TailGate 8 a b c d := by
  decide +kernel

private theorem tail_9 : ∀ a b c d : Fin 2, TailGate 9 a b c d := by
  decide +kernel

private theorem tail_10 : ∀ a b c d : Fin 2, TailGate 10 a b c d := by
  decide +kernel

private theorem tail_11 : ∀ a b c d : Fin 2, TailGate 11 a b c d := by
  decide +kernel

private theorem tail_12 : ∀ a b c d : Fin 2, TailGate 12 a b c d := by
  decide +kernel

private theorem tail_13 : ∀ a b c d : Fin 2, TailGate 13 a b c d := by
  decide +kernel

private theorem tail_14 : ∀ a b c d : Fin 2, TailGate 14 a b c d := by
  decide +kernel

private theorem tail_15 : ∀ a b c d : Fin 2, TailGate 15 a b c d := by
  decide +kernel

private theorem tail_16 : ∀ a b c d : Fin 2, TailGate 16 a b c d := by
  decide +kernel

private theorem tail_17 : ∀ a b c d : Fin 2, TailGate 17 a b c d := by
  decide +kernel

private theorem tail_18 : ∀ a b c d : Fin 2, TailGate 18 a b c d := by
  decide +kernel

theorem tail_certificate (z : Fin 19) (a b c d : Fin 2) :
    TailGate z a b c d := by
  rcases z with ⟨z,hz⟩
  have choices : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨
      z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tail_0 a b c d
  · exact tail_1 a b c d
  · exact tail_2 a b c d
  · exact tail_3 a b c d
  · exact tail_4 a b c d
  · exact tail_5 a b c d
  · exact tail_6 a b c d
  · exact tail_7 a b c d
  · exact tail_8 a b c d
  · exact tail_9 a b c d
  · exact tail_10 a b c d
  · exact tail_11 a b c d
  · exact tail_12 a b c d
  · exact tail_13 a b c d
  · exact tail_14 a b c d
  · exact tail_15 a b c d
  · exact tail_16 a b c d
  · exact tail_17 a b c d
  · exact tail_18 a b c d

theorem tail_values (z a c d y : Nat) (hd : d≤1) (p : TailCases z a c d y) :
    (z=9 ∨ z=11 ∨ z=16) ∧ (y=6 ∨ y=7) := by
  rcases p with h | h
  · exact ⟨Or.inl h.1,Or.inr h.2.2.2⟩
  · have yy:=h.2.2
    have ycases : y=6 ∨ y=7 := by omega
    rcases h.1 with h | h
    · exact ⟨Or.inr (Or.inl h.1),ycases⟩
    · exact ⟨Or.inr (Or.inr h.1),ycases⟩

#print axioms old_twelve_ports
#print axioms four_certificate
#print axioms four_nine_row
#print axioms four_values
#print axioms incoming_certificate
#print axioms incoming_values
#print axioms tail_certificate
#print axioms tail_values
end W20ScalarT240.Terminal29ThirteenSixteenFifth
