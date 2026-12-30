import P196.W20ScalarT240.Terminal13SevenElevenNineNinthAlgebra

namespace W20ScalarT240.Terminal13SevenElevenNineTenth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

def source12eleven (k j i : Fin 2) (p q r s t z : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,q,r,s,t,z]

def image13ten (k j i : Fin 2) (p q r s t z g : Nat) : List Nat :=
  (step 12 (source12eleven k j i p q r s t z) g).take 10

theorem incoming_fourteen_source (t : Fin 19) (d e f : Fin 2)
    (cut9 : e.val=(t.val+f.val)/10)
    (h : (t.val+d.val)%10+(7+9*d.val+e.val)%10=14) :
    t.val=7+9*e.val := by
  have tb : t.val≤18 := Nat.le_of_lt_succ t.isLt
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  rcases bit_cases d with rfl | rfl <;>
    rcases bit_cases e with rfl | rfl <;> omega

theorem tenth_image_value (k j i : Fin 2) (p q r s t z g : Nat) :
    (image13ten k j i p q r s t z g).getD 9 0=
      (z+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)%10+
        (t+(z+g)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem tenth_carry_value (k j i : Fin 2) (p q r s t z : Fin 19)
    (b c d e f g : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (hq : q.val=7+9*b.val)
    (hr : r.val=2+9*c.val) (hs : s.val=7+9*d.val)
    (ht : t.val=7+9*e.val) (cut10 : f.val=(z.val+g.val)/10) :
    (image13ten k j i p.val q.val r.val s.val t.val z.val g.val).getD 9 0=
      (z.val+e.val)%10+(7+9*e.val+f.val)%10 := by
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have inside : (q.val+(p.val+i.val)/10)/10=b.val := by
    rw [hq]
    rcases hp with hp | hp <;> rw [hp] <;> omega
  have middle : (r.val+b.val)/10=c.val := by
    rw [hr]
    rcases bit_cases c with rfl | rfl <;> omega
  have outside : (s.val+c.val)/10=d.val := by
    rw [hs]
    rcases bit_cases d with rfl | rfl <;> omega
  have last : (t.val+d.val)/10=e.val := by
    rw [ht]
    rcases bit_cases e with rfl | rfl <;> omega
  rw [tenth_image_value,inside,middle,outside,last,←cut10,ht]

theorem tenth_lower (z : Nat) (e f : Fin 2) :
    6≤(z+e.val)%10+(7+9*e.val+f.val)%10 := by
  have high : 6≤(7+9*e.val+f.val)%10 := by
    rcases bit_cases e with rfl | rfl <;>
      rcases bit_cases f with rfl | rfl <;> decide
  omega

def row14 (u : Nat) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,9,14,u] a.val).take 10

def row15 (u : Nat) (a b : Fin 2) : List Nat :=
  (step 14 (row14 u a) b.val).take 10

def row16 (u : Nat) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 u a b) c.val).take 10

def row17 (u : Nat) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 u a b c) d.val).take 9

private def InputGate (u : Nat) (a b : Fin 2) : Prop :=
  (u+a.val)/10=0 →
  ((row14 u a).getD 9 0+b.val)/10=0 →
  u=9 ∧ a.val=0 ∧ b.val=0 ∧
    row14 u a=[17,12,12,16,15,3,0,0,9,9]

private noncomputable instance (u : Nat) (a b : Fin 2) :
    Decidable (InputGate u a b) := by
  unfold InputGate
  infer_instance

private theorem at_6 : ∀ a b : Fin 2, InputGate 6 a b := by
  decide +kernel

private theorem at_7 : ∀ a b : Fin 2, InputGate 7 a b := by
  decide +kernel

private theorem at_8 : ∀ a b : Fin 2, InputGate 8 a b := by
  decide +kernel

private theorem at_9 : ∀ a b : Fin 2, InputGate 9 a b := by
  decide +kernel

theorem input_selected (u : Nat) (a b : Fin 2)
    (lo : 6≤u) (hi : u≤9)
    (cut13 : (u+a.val)/10=0)
    (cut14 : ((row14 u a).getD 9 0+b.val)/10=0) :
    u=9 ∧ a.val=0 ∧ b.val=0 ∧
      row14 u a=[17,12,12,16,15,3,0,0,9,9] := by
  have casesU : u=6 ∨ u=7 ∨ u=8 ∨ u=9 := by omega
  rcases casesU with rfl | rfl | rfl | rfl
  · exact at_6 a b cut13 cut14
  · exact at_7 a b cut13 cut14
  · exact at_8 a b cut13 cut14
  · exact at_9 a b cut13 cut14

theorem row15_fixed : row15 9 0 0=[8,11,6,10,13,9,3,0,9,18] := by
  decide +kernel

theorem row16_fixed : row16 9 0 0 1=[17,2,14,1,7,9,7,1,9,17] := by
  decide +kernel

theorem row17_fixed (d : Fin 2) :
    row17 9 0 0 1 d=[10,7,6,8,16,16,8,11,7] := by
  rcases bit_cases d with rfl | rfl <;> decide +kernel

theorem low_source (l : Nat) (hl : l≤1) :
    (norm [8,6,6,8,7,11,9,9,14,9] l).2=1 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem low_middle (l : Nat) (hl : l≤1) :
    (norm [17,12,12,16,15,3,0,0,9,9] l).2=0 := by
  have h : l=0 ∨ l=1 := by omega
  rcases h with rfl | rfl <;> rfl

#print axioms incoming_fourteen_source
#print axioms tenth_image_value
#print axioms tenth_carry_value
#print axioms tenth_lower
#print axioms input_selected
#print axioms row15_fixed
#print axioms row16_fixed
#print axioms row17_fixed
#print axioms low_source
#print axioms low_middle
end W20ScalarT240.Terminal13SevenElevenNineTenth
