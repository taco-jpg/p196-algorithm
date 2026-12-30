import P196.W20ScalarT240.Terminal13SevenTenLowHighAlgebra
import P196.W20ScalarT240.Terminal13SevenTenFutureAlgebra

namespace W20ScalarT240.Terminal13SevenTenHighHigh
open Terminal76Boundary
open Terminal13SevenTenLowHigh (u14 row14 row15 row16 row17)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def v15 (y a b : Nat) : Nat := u14 y a%10+1+(u14 y a+b)/10
def w16 (y a b c : Nat) : Nat := v15 y a b%10+(v15 y a b+c)%10
def t17 (y a b c d : Nat) : Nat :=
  (w16 y a b c+1)%10+6+(w16 y a b c+d)/10

private theorem row15_at_9 : ∀ a b : Fin 2,
    (9+a.val)/10=1 →
    (row15 9 a.val b.val).getD 6 0=v15 9 a.val b.val := by
  decide +kernel

private theorem row15_at_10 : ∀ a b : Fin 2,
    (10+a.val)/10=1 →
    (row15 10 a.val b.val).getD 6 0=v15 10 a.val b.val := by
  decide +kernel

private theorem row15_at_11 : ∀ a b : Fin 2,
    (11+a.val)/10=1 →
    (row15 11 a.val b.val).getD 6 0=v15 11 a.val b.val := by
  decide +kernel

private theorem row15_at_12 : ∀ a b : Fin 2,
    (12+a.val)/10=1 →
    (row15 12 a.val b.val).getD 6 0=v15 12 a.val b.val := by
  decide +kernel

private theorem row15_at_13 : ∀ a b : Fin 2,
    (13+a.val)/10=1 →
    (row15 13 a.val b.val).getD 6 0=v15 13 a.val b.val := by
  decide +kernel

private theorem row15_at_14 : ∀ a b : Fin 2,
    (14+a.val)/10=1 →
    (row15 14 a.val b.val).getD 6 0=v15 14 a.val b.val := by
  decide +kernel

private theorem row15_at_15 : ∀ a b : Fin 2,
    (15+a.val)/10=1 →
    (row15 15 a.val b.val).getD 6 0=v15 15 a.val b.val := by
  decide +kernel

private theorem row15_at_16 : ∀ a b : Fin 2,
    (16+a.val)/10=1 →
    (row15 16 a.val b.val).getD 6 0=v15 16 a.val b.val := by
  decide +kernel

theorem row15_scalar : ∀ y : Fin 17, ∀ a b : Fin 2,
    (y.val+a.val)/10=1 →
    (row15 y.val a.val b.val).getD 6 0=v15 y.val a.val b.val := by
  intro y a b gate13
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  rcases y with ⟨y,hy⟩
  change (y+a.val)/10=1 at gate13
  have ys : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 := by omega
  rcases ys with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row15_at_9 a b gate13
  · exact row15_at_10 a b gate13
  · exact row15_at_11 a b gate13
  · exact row15_at_12 a b gate13
  · exact row15_at_13 a b gate13
  · exact row15_at_14 a b gate13
  · exact row15_at_15 a b gate13
  · exact row15_at_16 a b gate13

private theorem source_at_9 : ∀ a b c : Fin 2,
    (9+a.val)/10=1 → (v15 9 a.val b.val+c.val)/10=1 →
    (9=13 ∧ a.val=1) ∨ (9=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_10 : ∀ a b c : Fin 2,
    (10+a.val)/10=1 → (v15 10 a.val b.val+c.val)/10=1 →
    (10=13 ∧ a.val=1) ∨ (10=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_11 : ∀ a b c : Fin 2,
    (11+a.val)/10=1 → (v15 11 a.val b.val+c.val)/10=1 →
    (11=13 ∧ a.val=1) ∨ (11=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_12 : ∀ a b c : Fin 2,
    (12+a.val)/10=1 → (v15 12 a.val b.val+c.val)/10=1 →
    (12=13 ∧ a.val=1) ∨ (12=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_13 : ∀ a b c : Fin 2,
    (13+a.val)/10=1 → (v15 13 a.val b.val+c.val)/10=1 →
    (13=13 ∧ a.val=1) ∨ (13=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_14 : ∀ a b c : Fin 2,
    (14+a.val)/10=1 → (v15 14 a.val b.val+c.val)/10=1 →
    (14=13 ∧ a.val=1) ∨ (14=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_15 : ∀ a b c : Fin 2,
    (15+a.val)/10=1 → (v15 15 a.val b.val+c.val)/10=1 →
    (15=13 ∧ a.val=1) ∨ (15=14 ∧ a.val=0) := by
  decide +kernel

private theorem source_at_16 : ∀ a b c : Fin 2,
    (16+a.val)/10=1 → (v15 16 a.val b.val+c.val)/10=1 →
    (16=13 ∧ a.val=1) ∨ (16=14 ∧ a.val=0) := by
  decide +kernel

theorem source_certificate : ∀ y : Fin 17, ∀ a b c : Fin 2,
    (y.val+a.val)/10=1 → (v15 y.val a.val b.val+c.val)/10=1 →
    (y.val=13 ∧ a.val=1) ∨ (y.val=14 ∧ a.val=0) := by
  intro y a b c gate13 gate15
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  rcases y with ⟨y,hy⟩
  change (y+a.val)/10=1 at gate13
  have ys : y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=14 ∨ y=15 ∨ y=16 := by omega
  rcases ys with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact source_at_9 a b c gate13 gate15
  · exact source_at_10 a b c gate13 gate15
  · exact source_at_11 a b c gate13 gate15
  · exact source_at_12 a b c gate13 gate15
  · exact source_at_13 a b c gate13 gate15
  · exact source_at_14 a b c gate13 gate15
  · exact source_at_15 a b c gate13 gate15
  · exact source_at_16 a b c gate13 gate15

def HighCases (y a b c d e t : Nat) : Prop :=
  (y=13 ∧ a=1 ∧ c=1 ∧ t=6+d) ∨
  (y=14 ∧ a=0 ∧ b=0 ∧ t=7+c) ∨
  (y=14 ∧ a=0 ∧ b=1 ∧ c=0 ∧ e=0 ∧ t=9)

def HighRows (y a b c d e : Nat) : Prop :=
  row14 y a=[17,12,12,16,15,1,u14 y a] ∧
  row15 y a b=[8,11,6,10,13,7,v15 y a b] ∧
  row16 y a b c=[17,2,14,1,7,16,w16 y a b c] ∧
  row17 y a b c d=[10,7,6,8,14,t17 y a b c d] ∧
  HighCases y a b c d e (t17 y a b c d)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (y a b c d e : Nat) :
    Decidable (HighRows y a b c d e) := by
  unfold HighRows HighCases
  infer_instance

private theorem repair_two_cases (b : Fin 2) : b=0 ∨ b=1 := by
  have values : b.val=0 ∨ b.val=1 := by have bound := b.isLt; omega
  rcases values with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

set_option synthInstance.maxSize 16384 in
private theorem thirteen_trace_00 : ∀ d e : Fin 2,
    ((row15 13 1 0).getD 6 0+0)/10=1 →
    ((row17 13 1 0 0 d.val).getD 5 0+e.val)/10=0 →
    HighRows 13 1 0 0 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem thirteen_trace_01 : ∀ d e : Fin 2,
    ((row15 13 1 0).getD 6 0+1)/10=1 →
    ((row17 13 1 0 1 d.val).getD 5 0+e.val)/10=0 →
    HighRows 13 1 0 1 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem thirteen_trace_10 : ∀ d e : Fin 2,
    ((row15 13 1 1).getD 6 0+0)/10=1 →
    ((row17 13 1 1 0 d.val).getD 5 0+e.val)/10=0 →
    HighRows 13 1 1 0 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem thirteen_trace_11 : ∀ d e : Fin 2,
    ((row15 13 1 1).getD 6 0+1)/10=1 →
    ((row17 13 1 1 1 d.val).getD 5 0+e.val)/10=0 →
    HighRows 13 1 1 1 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

private theorem thirteen_trace : ∀ b c d e : Fin 2,
    ((row15 13 1 b.val).getD 6 0+c.val)/10=1 →
    ((row17 13 1 b.val c.val d.val).getD 5 0+e.val)/10=0 →
    HighRows 13 1 b.val c.val d.val e.val := by
  intro b c d e gate15 gate17
  rcases repair_two_cases b with rfl | rfl
  · rcases repair_two_cases c with rfl | rfl
    · exact thirteen_trace_00 d e gate15 gate17
    · exact thirteen_trace_01 d e gate15 gate17
  · rcases repair_two_cases c with rfl | rfl
    · exact thirteen_trace_10 d e gate15 gate17
    · exact thirteen_trace_11 d e gate15 gate17

set_option synthInstance.maxSize 16384 in
private theorem fourteen_trace_00 : ∀ d e : Fin 2,
    ((row15 14 0 0).getD 6 0+0)/10=1 →
    ((row17 14 0 0 0 d.val).getD 5 0+e.val)/10=0 →
    HighRows 14 0 0 0 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem fourteen_trace_01 : ∀ d e : Fin 2,
    ((row15 14 0 0).getD 6 0+1)/10=1 →
    ((row17 14 0 0 1 d.val).getD 5 0+e.val)/10=0 →
    HighRows 14 0 0 1 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem fourteen_trace_10 : ∀ d e : Fin 2,
    ((row15 14 0 1).getD 6 0+0)/10=1 →
    ((row17 14 0 1 0 d.val).getD 5 0+e.val)/10=0 →
    HighRows 14 0 1 0 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem fourteen_trace_11 : ∀ d e : Fin 2,
    ((row15 14 0 1).getD 6 0+1)/10=1 →
    ((row17 14 0 1 1 d.val).getD 5 0+e.val)/10=0 →
    HighRows 14 0 1 1 d.val e.val := by
  unfold HighRows HighCases
  decide +kernel

private theorem fourteen_trace : ∀ b c d e : Fin 2,
    ((row15 14 0 b.val).getD 6 0+c.val)/10=1 →
    ((row17 14 0 b.val c.val d.val).getD 5 0+e.val)/10=0 →
    HighRows 14 0 b.val c.val d.val e.val := by
  intro b c d e gate15 gate17
  rcases repair_two_cases b with rfl | rfl
  · rcases repair_two_cases c with rfl | rfl
    · exact fourteen_trace_00 d e gate15 gate17
    · exact fourteen_trace_01 d e gate15 gate17
  · rcases repair_two_cases c with rfl | rfl
    · exact fourteen_trace_10 d e gate15 gate17
    · exact fourteen_trace_11 d e gate15 gate17

theorem early_certificate (y : Fin 19) (a b c d e : Fin 2)
    (hy : y.val≤16) (gate13 : (y.val+a.val)/10=1)
    (gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=1)
    (gate17 : ((row17 y.val a.val b.val c.val d.val).getD 5 0+e.val)/10=0) :
    HighRows y.val a.val b.val c.val d.val e.val := by
  let yy : Fin 17 := ⟨y.val,Nat.lt_succ_of_le hy⟩
  have scalar := row15_scalar yy a b gate13
  have gate15' : (v15 y.val a.val b.val+c.val)/10=1 := by
    rw [scalar] at gate15
    exact gate15
  have choices := source_certificate yy a b c gate13 gate15'
  change (y.val=13 ∧ a.val=1) ∨ (y.val=14 ∧ a.val=0) at choices
  rcases choices with h | h
  · simpa only [h.1,h.2] using thirteen_trace b c d e
      (by simpa only [h.1,h.2] using gate15)
      (by simpa only [h.1,h.2] using gate17)
  · simpa only [h.1,h.2] using fourteen_trace b c d e
      (by simpa only [h.1,h.2] using gate15)
      (by simpa only [h.1,h.2] using gate17)

def SourceCases (y a b c d e t : Nat) : Prop :=
  (y=13 ∧ a=1 ∧ c=1 ∧ t=6+d) ∨
  (y=14 ∧ a=0 ∧ b=0 ∧ c=1 ∧ t=8) ∨
  (y=14 ∧ a=0 ∧ b=1 ∧ c=0 ∧ e=0 ∧ t=9)

theorem remove_shifted_dead (y a b c d e t : Nat) (hc : c≤1)
    (p : HighCases y a b c d e t)
    (safe : ¬(y=14 ∧ a=0 ∧ b=0 ∧ c=0)) :
    SourceCases y a b c d e t := by
  unfold SourceCases
  rcases p with p | p | p
  · exact Or.inl p
  · have c_one : c=1 := by omega
    exact Or.inr (Or.inl ⟨p.1,p.2.1,p.2.2.1,c_one,by omega⟩)
  · exact Or.inr (Or.inr p)

theorem source_bounds (y a b c d e t : Nat) (hd : d≤1)
    (p : SourceCases y a b c d e t) : 6≤t ∧ t≤9 := by
  rcases p with p | p | p <;> omega

def late18 (x e : Nat) : List Nat := (step 17 [10,7,6,8,14,x] e).take 6
def late19 (x e f : Nat) : List Nat := (step 18 (late18 x e) f).take 6

private theorem nineteen_at_0 : ∀ e f g : Fin 2,
    (6+0+e.val)/10=0 →
    ((late19 (6+0) e.val f.val).getD 5 0+g.val)/10=1 := by
  decide +kernel

private theorem nineteen_at_1 : ∀ e f g : Fin 2,
    (6+1+e.val)/10=0 →
    ((late19 (6+1) e.val f.val).getD 5 0+g.val)/10=1 := by
  decide +kernel

private theorem nineteen_at_2 : ∀ e f g : Fin 2,
    (6+2+e.val)/10=0 →
    ((late19 (6+2) e.val f.val).getD 5 0+g.val)/10=1 := by
  decide +kernel

private theorem nineteen_at_3 : ∀ e f g : Fin 2,
    (6+3+e.val)/10=0 →
    ((late19 (6+3) e.val f.val).getD 5 0+g.val)/10=1 := by
  decide +kernel

theorem nineteen_high : ∀ x : Fin 4, ∀ e f g : Fin 2,
    (6+x.val+e.val)/10=0 →
    ((late19 (6+x.val) e.val f.val).getD 5 0+g.val)/10=1 := by
  intro x e f g gate17
  rcases x with ⟨x,hx⟩
  have xs : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases xs with rfl | rfl | rfl | rfl
  · exact nineteen_at_0 e f g gate17
  · exact nineteen_at_1 e f g gate17
  · exact nineteen_at_2 e f g gate17
  · exact nineteen_at_3 e f g gate17

def RefinedPorts (a c e g v z : Nat) : Prop :=
  (a=0 ∧ c=0 ∧ e=1 ∧ g=0 ∧ v=6 ∧ z=0) ∨
  (a=0 ∧ c=0 ∧ e=1 ∧ g=1 ∧ v=7 ∧ z=0) ∨
  (a=0 ∧ c=1 ∧ e=0 ∧ g=0 ∧ v=8 ∧ z=1) ∨
  (a=1 ∧ c=0 ∧ e=1 ∧ g=1 ∧ v=6 ∧ z=0) ∨
  (a=1 ∧ c=1 ∧ e=0 ∧ g=1 ∧ v=8 ∧ z=1)

theorem ports_refine (a c e g v z : Nat)
    (p : Terminal13SevenTenFuture.Ports a c e g v z)
    (high : a=1 → c=1 → g=1) : RefinedPorts a c e g v z := by
  unfold Terminal13SevenTenFuture.Ports at p
  unfold RefinedPorts
  rcases p with p | p | p | p | p | p
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr (Or.inl p))
  · exact Or.inr (Or.inr (Or.inr (Or.inl p)))
  · have one := high p.1 p.2.1
    have zero := p.2.2.2.1
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr p)))

#print axioms row15_scalar
#print axioms source_certificate
#print axioms early_certificate
#print axioms remove_shifted_dead
#print axioms source_bounds
#print axioms nineteen_high
#print axioms ports_refine
end W20ScalarT240.Terminal13SevenTenHighHigh
