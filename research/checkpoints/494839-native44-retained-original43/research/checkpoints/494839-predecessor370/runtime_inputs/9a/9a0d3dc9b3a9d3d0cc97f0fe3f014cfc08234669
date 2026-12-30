import P196.W20ScalarT240.Terminal13SevenElevenIncomingAlgebra

namespace W20ScalarT240.Terminal13SevenElevenNineNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source12ten (k j i : Fin 2) (p q r s t : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,q,r,s,t]

def image13nine (k j i : Fin 2) (p q r s t f : Nat) : List Nat :=
  (step 12 (source12ten k j i p q r s t) f).take 9

private theorem bit_cases : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

theorem incoming_nine_source (s : Fin 19) (c d e : Fin 2)
    (cut8 : d.val=(s.val+e.val)/10)
    (h : (s.val+c.val)%10+(2+9*c.val+d.val)%10=9) :
    s.val=7+9*d.val := by
  have sb : s.val≤18 := Nat.le_of_lt_succ s.isLt
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl <;> omega

theorem ninth_image_value (k j i : Fin 2) (p q r s t f : Nat) :
    (image13nine k j i p q r s t f).getD 8 0=
      (t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)%10+(s+(t+f)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem ninth_carry_value (k j i : Fin 2) (p q r s t : Fin 19)
    (b c d e f : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (hq : q.val=7+9*b.val)
    (hr : r.val=2+9*c.val) (hs : s.val=7+9*d.val)
    (cut9 : e.val=(t.val+f.val)/10) :
    (image13nine k j i p.val q.val r.val s.val t.val f.val).getD 8 0=
      (t.val+d.val)%10+(7+9*d.val+e.val)%10 := by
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
  rw [ninth_image_value,inside,middle,outside,←cut9,hs]

theorem ninth_upper (t : Nat) (d e : Fin 2) :
    (t+d.val)%10+(7+9*d.val+e.val)%10≤17 := by
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have low : (t+d.val)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have high : (7+9*d.val+e.val)%10≤8 := by
    rcases bit_cases d with rfl | rfl <;> omega
  omega

def row14 (z : Nat) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,9,z] a.val).take 9

def row15 (z : Nat) (a b : Fin 2) : List Nat :=
  (step 14 (row14 z a) b.val).take 9

def row16 (z : Nat) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 z a b) c.val).take 9

def row17 (z : Nat) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 z a b c) d.val).take 8

def Profile (z a b c d e : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  z=14 ∧ a=0 ∧ b=0 ∧ c=1 ∧
  q14=[17,12,12,16,15,3,0,0,9] ∧
  q15=[8,11,6,10,13,9,3,0,9] ∧
  q16=[17,2,14,1,7,9,7,1,9] ∧
  q17=[10,7,6,8,16,16,8,10+d]

private def Gate (z : Nat) (a b c d e : Fin 2) : Prop :=
  (z+a.val)/10=1 →
  ((row15 z a b).getD 8 0+c.val)/10=1 →
  ((row17 z a b c d).getD 7 0+e.val)/10=1 →
  Profile z a.val b.val c.val d.val e.val
    (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Nat) (a b c d e : Fin 2) :
    Decidable (Gate z a b c d e) := by
  unfold Gate Profile
  infer_instance

private theorem at_9 : ∀ a b c d e : Fin 2, Gate 9 a b c d e := by
  decide +kernel

private theorem at_10 : ∀ a b c d e : Fin 2, Gate 10 a b c d e := by
  decide +kernel

private theorem at_11 : ∀ a b c d e : Fin 2, Gate 11 a b c d e := by
  decide +kernel

private theorem at_12 : ∀ a b c d e : Fin 2, Gate 12 a b c d e := by
  decide +kernel

private theorem at_13 : ∀ a b c d e : Fin 2, Gate 13 a b c d e := by
  decide +kernel

private theorem at_14 : ∀ a b c d e : Fin 2, Gate 14 a b c d e := by
  decide +kernel

private theorem at_15 : ∀ a b c d e : Fin 2, Gate 15 a b c d e := by
  decide +kernel

private theorem at_16 : ∀ a b c d e : Fin 2, Gate 16 a b c d e := by
  decide +kernel

private theorem at_17 : ∀ a b c d e : Fin 2, Gate 17 a b c d e := by
  decide +kernel

theorem certificate (z : Nat) (a b c d e : Fin 2)
    (lo : 9≤z) (hi : z≤17)
    (gate13 : (z+a.val)/10=1)
    (gate15 : ((row15 z a b).getD 8 0+c.val)/10=1)
    (gate17 : ((row17 z a b c d).getD 7 0+e.val)/10=1) :
    Profile z a.val b.val c.val d.val e.val
      (row14 z a) (row15 z a b) (row16 z a b c) (row17 z a b c d) := by
  have hz : z=9 ∨ z=10 ∨ z=11 ∨ z=12 ∨ z=13 ∨ z=14 ∨ z=15 ∨ z=16 ∨ z=17 := by omega
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at_9 a b c d e gate13 gate15 gate17
  · exact at_10 a b c d e gate13 gate15 gate17
  · exact at_11 a b c d e gate13 gate15 gate17
  · exact at_12 a b c d e gate13 gate15 gate17
  · exact at_13 a b c d e gate13 gate15 gate17
  · exact at_14 a b c d e gate13 gate15 gate17
  · exact at_15 a b c d e gate13 gate15 gate17
  · exact at_16 a b c d e gate13 gate15 gate17
  · exact at_17 a b c d e gate13 gate15 gate17

#print axioms incoming_nine_source
#print axioms ninth_image_value
#print axioms ninth_carry_value
#print axioms ninth_upper
#print axioms certificate
end W20ScalarT240.Terminal13SevenElevenNineNinth
