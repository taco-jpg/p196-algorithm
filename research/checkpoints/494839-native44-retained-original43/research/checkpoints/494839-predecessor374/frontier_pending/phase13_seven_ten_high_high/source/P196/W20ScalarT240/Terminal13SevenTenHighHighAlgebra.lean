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

theorem row15_scalar : ∀ y : Fin 17, ∀ a b : Fin 2,
    (y.val+a.val)/10=1 →
    (row15 y.val a.val b.val).getD 6 0=v15 y.val a.val b.val := by
  decide +kernel

theorem source_certificate : ∀ y : Fin 17, ∀ a b c : Fin 2,
    (y.val+a.val)/10=1 → (v15 y.val a.val b.val+c.val)/10=1 →
    (y.val=13 ∧ a.val=1) ∨ (y.val=14 ∧ a.val=0) := by
  decide +kernel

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

private theorem thirteen_trace : ∀ b c d e : Fin 2,
    ((row15 13 1 b.val).getD 6 0+c.val)/10=1 →
    ((row17 13 1 b.val c.val d.val).getD 5 0+e.val)/10=0 →
    HighRows 13 1 b.val c.val d.val e.val := by
  decide +kernel

private theorem fourteen_trace : ∀ b c d e : Fin 2,
    ((row15 14 0 b.val).getD 6 0+c.val)/10=1 →
    ((row17 14 0 b.val c.val d.val).getD 5 0+e.val)/10=0 →
    HighRows 14 0 b.val c.val d.val e.val := by
  decide +kernel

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

theorem nineteen_high : ∀ x : Fin 4, ∀ e f g : Fin 2,
    (6+x.val+e.val)/10=0 →
    ((late19 (6+x.val) e.val f.val).getD 5 0+g.val)/10=1 := by
  decide +kernel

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
  omega

#print axioms row15_scalar
#print axioms source_certificate
#print axioms early_certificate
#print axioms remove_shifted_dead
#print axioms source_bounds
#print axioms nineteen_high
#print axioms ports_refine
end W20ScalarT240.Terminal13SevenTenHighHigh
