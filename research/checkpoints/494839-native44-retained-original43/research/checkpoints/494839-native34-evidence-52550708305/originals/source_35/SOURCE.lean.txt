import P196.W20ScalarT240.Terminal13SevenTenThirteenNextAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (y a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,y] a).take 9
def row15 (y a b : Nat) : List Nat := (step 14 (row14 y a) b).take 9
def row16 (y a b c : Nat) : List Nat := (step 15 (row15 y a b) c).take 9
def row17 (y a b c d : Nat) : List Nat := (step 16 (row16 y a b c) d).take 8

def u14 (y a : Nat) : Nat := y%10+(y+a)%10
def v15 (y a : Nat) : Nat := (u14 y a+1)%10
def w16 (y a c : Nat) : Nat := v15 y a%10+(v15 y a+c)%10
def t17 (y a c d : Nat) : Nat := (w16 y a c+1)%10+8+(w16 y a c+d)/10

def EarlyRows (y a b c d : Nat) : Prop :=
  row14 y a=[17,12,12,16,15,0,18,9,u14 y a] ∧
  row15 y a b=[8,11,6,10,13,6,9,9,v15 y a] ∧
  row16 y a b c=[17,2,14,1,7,13,18,18,w16 y a c] ∧
  row17 y a b c d=[10,7,6,8,11,13,18,t17 y a c d]

def BranchCases (y a b c d e t : Nat) : Prop :=
  ((y=9 ∨ y=14) ∧ a=1 ∧ b=1 ∧ c=0 ∧ t=9 ∧ e=0) ∨
  (y=16 ∧ a=1 ∧ c=1 ∧ d+e≤1 ∧ t=8+d)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (y a b c d : Nat) : Decidable (EarlyRows y a b c d) := by
  unfold EarlyRows
  infer_instance

set_option synthInstance.maxSize 16384 in
private noncomputable instance (y a b c d e t : Nat) : Decidable (BranchCases y a b c d e t) := by
  unfold BranchCases
  infer_instance

private theorem cell_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((row14 9 a.val).getD 8 0+b.val)/10=1 →
    ((row15 9 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 9 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 9 a.val b.val c.val d.val ∧
      BranchCases 9 a.val b.val c.val d.val e.val (t17 9 a.val c.val d.val) := by
  decide +kernel

private theorem cell_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((row14 10 a.val).getD 8 0+b.val)/10=1 →
    ((row15 10 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 10 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 10 a.val b.val c.val d.val ∧
      BranchCases 10 a.val b.val c.val d.val e.val (t17 10 a.val c.val d.val) := by
  decide +kernel

private theorem cell_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((row14 11 a.val).getD 8 0+b.val)/10=1 →
    ((row15 11 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 11 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 11 a.val b.val c.val d.val ∧
      BranchCases 11 a.val b.val c.val d.val e.val (t17 11 a.val c.val d.val) := by
  decide +kernel

private theorem cell_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((row14 12 a.val).getD 8 0+b.val)/10=1 →
    ((row15 12 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 12 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 12 a.val b.val c.val d.val ∧
      BranchCases 12 a.val b.val c.val d.val e.val (t17 12 a.val c.val d.val) := by
  decide +kernel

private theorem cell_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((row14 13 a.val).getD 8 0+b.val)/10=1 →
    ((row15 13 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 13 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 13 a.val b.val c.val d.val ∧
      BranchCases 13 a.val b.val c.val d.val e.val (t17 13 a.val c.val d.val) := by
  decide +kernel

private theorem cell_14 : ∀ a b c d e : Fin 2,
    (14+a.val)/10=1 →
    ((row14 14 a.val).getD 8 0+b.val)/10=1 →
    ((row15 14 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 14 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 14 a.val b.val c.val d.val ∧
      BranchCases 14 a.val b.val c.val d.val e.val (t17 14 a.val c.val d.val) := by
  decide +kernel

private theorem cell_15 : ∀ a b c d e : Fin 2,
    (15+a.val)/10=1 →
    ((row14 15 a.val).getD 8 0+b.val)/10=1 →
    ((row15 15 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 15 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 15 a.val b.val c.val d.val ∧
      BranchCases 15 a.val b.val c.val d.val e.val (t17 15 a.val c.val d.val) := by
  decide +kernel

private theorem cell_16 : ∀ a b c d e : Fin 2,
    (16+a.val)/10=1 →
    ((row14 16 a.val).getD 8 0+b.val)/10=1 →
    ((row15 16 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 16 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 16 a.val b.val c.val d.val ∧
      BranchCases 16 a.val b.val c.val d.val e.val (t17 16 a.val c.val d.val) := by
  decide +kernel

private theorem cell_17 : ∀ a b c d e : Fin 2,
    (17+a.val)/10=1 →
    ((row14 17 a.val).getD 8 0+b.val)/10=1 →
    ((row15 17 a.val b.val).getD 8 0+c.val)/10=0 →
    ((row17 17 a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
    EarlyRows 17 a.val b.val c.val d.val ∧
      BranchCases 17 a.val b.val c.val d.val e.val (t17 17 a.val c.val d.val) := by
  decide +kernel

theorem early_certificate (y : Fin 19) (a b c d e : Fin 2)
    (lower : 9≤y.val) (upper : y.val≤17)
    (gate13 : (y.val+a.val)/10=1)
    (gate14 : ((row14 y.val a.val).getD 8 0+b.val)/10=1)
    (gate15 : ((row15 y.val a.val b.val).getD 8 0+c.val)/10=0)
    (gate17 : ((row17 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=0) :
    EarlyRows y.val a.val b.val c.val d.val ∧
      BranchCases y.val a.val b.val c.val d.val e.val (t17 y.val a.val c.val d.val) := by
  rcases y with ⟨y,hy⟩
  change 9≤y at lower
  change y≤17 at upper
  have ys : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 ∨ y=17 := by omega
  rcases ys with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_9 a b c d e gate13 gate14 gate15 gate17
  · exact cell_10 a b c d e gate13 gate14 gate15 gate17
  · exact cell_11 a b c d e gate13 gate14 gate15 gate17
  · exact cell_12 a b c d e gate13 gate14 gate15 gate17
  · exact cell_13 a b c d e gate13 gate14 gate15 gate17
  · exact cell_14 a b c d e gate13 gate14 gate15 gate17
  · exact cell_15 a b c d e gate13 gate14 gate15 gate17
  · exact cell_16 a b c d e gate13 gate14 gate15 gate17
  · exact cell_17 a b c d e gate13 gate14 gate15 gate17

def RefinedCases (y a b c d : Nat) : Prop :=
  ((y=9 ∨ y=14) ∧ a=1 ∧ b=1 ∧ c=0) ∨
  (y=16 ∧ a=1 ∧ c=1 ∧ d=1)

theorem remove_eight (y a b c d e t : Nat) (db : d≤1)
    (p : BranchCases y a b c d e t) (no8 : t≠8) :
    RefinedCases y a b c d ∧ t=9 ∧ e=0 := by
  rcases p with p | p
  · exact ⟨Or.inl ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩,p.2.2.2.2.1,p.2.2.2.2.2⟩
  · have done : d=1 := by omega
    exact ⟨Or.inr ⟨p.1,p.2.1,p.2.2.1,done⟩,by omega,by omega⟩

theorem refined_values (y a b c d : Nat) (p : RefinedCases y a b c d) :
    (y=9 ∨ y=14 ∨ y=16) ∧ a=1 := by
  rcases p with p | p <;> omega

theorem old_ports (x a b c z : Nat)
    (p : Terminal13SevenTenThirteenNext.SourceCases x a b c (17+z))
    (x9 : x=9) (z1 : z=1) : b=1 ∧ c=0 := by
  rcases p with p | p | p <;> omega


theorem next_relation (z e g i t : Nat)
    (p : Terminal13SevenTenThirteenNext.NextCases z e g i t)
    (z1 : z=1) (e0 : e=0) (g1 : g=1) : i=0 := by
  rcases p with p | p | p | p | p <;> omega

def bad18 : List Nat := (step 17 [10,7,6,8,11,13,18,8] 1).take 8
def bad19 (f : Nat) : List Nat := (step 18 bad18 f).take 8
def bad20 (f g : Nat) : List Nat := (step 19 (bad19 f) g).take 8
def bad21 (f g h : Nat) : List Nat := (step 20 (bad20 f g) h).take 7

theorem eight_rows : ∀ f g h : Fin 2,
    bad18=[1,15,12,17,3,8,17,18] ∧
    bad19 f.val=[6,7,9,11,11,11,16,17] ∧
    bad20 f.val g.val=[12,15,9,3,4,4,14,15+g.val] ∧
    bad21 f.val g.val h.val=[9,5,13,7,8,9,11+g.val] := by
  decide +kernel

#print axioms early_certificate
#print axioms remove_eight
#print axioms refined_values
#print axioms old_ports
#print axioms next_relation
#print axioms eight_rows
end W20ScalarT240.Terminal13SevenTenThirteenEighteen
