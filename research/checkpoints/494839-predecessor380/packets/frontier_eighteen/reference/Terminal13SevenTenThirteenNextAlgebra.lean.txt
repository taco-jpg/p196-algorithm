import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def u14 (x a : Nat) : Nat := x%10+(x+a)%10
def v15 (x a b : Nat) : Nat := (u14 x a+1)%10+8+(u14 x a+b)/10
def w16 (x a b c : Nat) : Nat := v15 x a b%10+(v15 x a b+c)%10
def t17 (x a b c d : Nat) : Nat :=
  (w16 x a b c+1)%10+8+(w16 x a b c+d)/10

def row14 (x a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,x] a).take 8
def row15 (x a b : Nat) : List Nat := (step 14 (row14 x a) b).take 8
def row16 (x a b c : Nat) : List Nat := (step 15 (row15 x a b) c).take 8
def row17 (x a b c d : Nat) : List Nat := (step 16 (row16 x a b c) d).take 7

theorem row15_scalar : ∀ x : Fin 19, ∀ a b : Fin 2,
    (x.val+a.val)/10=1 →
    (row15 x.val a.val b.val).getD 7 0=v15 x.val a.val b.val := by
  decide +kernel

theorem source_certificate : ∀ x : Fin 19, ∀ a b c : Fin 2,
    (x.val+a.val)/10=1 → (v15 x.val a.val b.val+c.val)/10=0 →
    ((x.val=9 ∨ x.val=14) ∧ a.val=1) ∨ (x.val=10 ∧ a.val=0) := by
  decide +kernel

def EarlyCases (x a b c t : Nat) : Prop :=
  ((x=9 ∨ x=14) ∧ a=1 ∧ b=0 ∧ t=16+c) ∨
  ((x=9 ∨ x=14) ∧ a=1 ∧ b=1 ∧ c=0 ∧ t=18) ∨
  (x=10 ∧ a=0 ∧ c=0 ∧ t=18)

def EarlyRows (x a b c d : Nat) : Prop :=
  row14 x a=[17,12,12,16,15,0,18,u14 x a] ∧
  row15 x a b=[8,11,6,10,13,6,9,v15 x a b] ∧
  row16 x a b c=[17,2,14,1,7,13,18,w16 x a b c] ∧
  row17 x a b c d=[10,7,6,8,11,13,t17 x a b c d] ∧
  EarlyCases x a b c (t17 x a b c d)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (x a b c d : Nat) : Decidable (EarlyRows x a b c d) := by
  unfold EarlyRows EarlyCases
  infer_instance

private theorem nine_trace : ∀ b c d : Fin 2,
    ((row15 9 1 b.val).getD 7 0+c.val)/10=0 →
    EarlyRows 9 1 b.val c.val d.val := by
  decide +kernel

private theorem ten_trace : ∀ b c d : Fin 2,
    ((row15 10 0 b.val).getD 7 0+c.val)/10=0 →
    EarlyRows 10 0 b.val c.val d.val := by
  decide +kernel

private theorem fourteen_trace : ∀ b c d : Fin 2,
    ((row15 14 1 b.val).getD 7 0+c.val)/10=0 →
    EarlyRows 14 1 b.val c.val d.val := by
  decide +kernel

theorem early_certificate (x : Fin 19) (a b c d : Fin 2)
    (gate13 : (x.val+a.val)/10=1)
    (gate15 : ((row15 x.val a.val b.val).getD 7 0+c.val)/10=0) :
    EarlyRows x.val a.val b.val c.val d.val := by
  have scalar := row15_scalar x a b gate13
  have gate15s : (v15 x.val a.val b.val+c.val)/10=0 := by
    rw [scalar] at gate15
    exact gate15
  have choices := source_certificate x a b c gate13 gate15s
  rcases choices with h | h
  · rcases h.1 with hx | hx
    · simpa only [hx,h.2] using nine_trace b c d
        (by simpa only [hx,h.2] using gate15)
    · simpa only [hx,h.2] using fourteen_trace b c d
        (by simpa only [hx,h.2] using gate15)
  · simpa only [h.1,h.2] using ten_trace b c d
      (by simpa only [h.1,h.2] using gate15)

def SourceCases (x a b c t : Nat) : Prop :=
  ((x=9 ∨ x=14) ∧ a=1 ∧ b=0 ∧ c=1 ∧ t=17) ∨
  ((x=9 ∨ x=14) ∧ a=1 ∧ b=1 ∧ c=0 ∧ t=18) ∨
  (x=10 ∧ a=0 ∧ c=0 ∧ t=18)

theorem remove_dual (x a b c t : Nat) (hc : c≤1)
    (p : EarlyCases x a b c t) (safe : ¬(u14 x a=9 ∧ b=0 ∧ c=0)) :
    SourceCases x a b c t := by
  unfold SourceCases
  rcases p with p | p | p
  · have u9 : u14 x a=9 := by
      rcases p.1 with hx | hx
      · simpa only [hx,p.2.1,u14]
      · simpa only [hx,p.2.1,u14]
    have cone : c=1 := by omega
    exact Or.inl ⟨p.1,p.2.1,p.2.2.1,cone,by omega⟩
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr p)

theorem source_values (x a b c t : Nat) (p : SourceCases x a b c t) :
    (x=9 ∨ x=10 ∨ x=14) ∧ (t=17 ∨ t=18) := by
  rcases p with p | p | p <;> omega

def u20 (z e g : Nat) : Nat := 9+4*z+2*e+g
def value21 (z e g h : Nat) : Nat := u20 z e g%10+4+(u20 z e g+h)/10

def late18 (z e : Nat) : List Nat := (step 17 [10,7,6,8,11,13,17+z] e).take 7
def late19 (z e f : Nat) : List Nat := (step 18 (late18 z e) f).take 7
def late20 (z e f g : Nat) : List Nat := (step 19 (late19 z e f) g).take 7
def late21 (z e f g h : Nat) : List Nat := (step 20 (late20 z e f g) h).take 6

def LateRows (z e f g h : Nat) : Prop :=
  late18 z e=[1,15,12,17,3,8,15+2*z+e] ∧
  late19 z e f=[6,7,9,11,11,11,14+2*z+e] ∧
  late20 z e f g=[12,15,9,3,4,4,u20 z e g] ∧
  late21 z e f g h=[9,5,13,7,8,value21 z e g h]

private noncomputable instance (z e f g h : Nat) : Decidable (LateRows z e f g h) := by
  unfold LateRows
  infer_instance

theorem late_trace : ∀ z e f g h : Fin 2, LateRows z.val e.val f.val g.val h.val := by
  decide +kernel

theorem late_old_carries : ∀ z e f g : Fin 2,
    (15+2*z.val+e.val+f.val)/10=1 ∧
    (14+2*z.val+e.val+g.val)/10=1 := by
  decide +kernel

def NextCases (z e g i t : Nat) : Prop :=
  (z=0 ∧ e=0 ∧ g=1 ∧ t=5) ∨
  (z=0 ∧ e=1 ∧ g=0 ∧ t=6) ∨
  (z=0 ∧ e=1 ∧ g=1 ∧ t=7) ∨
  (z=1 ∧ e=0 ∧ g=0 ∧ t=8) ∨
  (z=1 ∧ e=0 ∧ g=1 ∧ i=0 ∧ t=9)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (z e g i t : Nat) : Decidable (NextCases z e g i t) := by
  unfold NextCases
  infer_instance

theorem late_select : ∀ z e g h i : Fin 2,
    (value21 z.val e.val g.val h.val+i.val)/10=0 →
    (u20 z.val e.val g.val+h.val)/10=1 ∧
    NextCases z.val e.val g.val i.val (value21 z.val e.val g.val h.val) := by
  decide +kernel

theorem next_values (z e g i t : Nat) (p : NextCases z e g i t) :
    t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by
  rcases p with p | p | p | p | p <;> omega

#print axioms row15_scalar
#print axioms source_certificate
#print axioms early_certificate
#print axioms remove_dual
#print axioms source_values
#print axioms late_trace
#print axioms late_old_carries
#print axioms late_select
#print axioms next_values
end W20ScalarT240.Terminal13SevenTenThirteenNext
