import P196.W20ScalarT240.Terminal13SevenTenThirteenNextAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNoFive
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def six22 (a : Nat) : List Nat := (step 21 [9,5,13,7,8,5] a).take 6
def six23 (a b : Nat) : List Nat := (step 22 (six22 a) b).take 6

theorem sixth_ports : ∀ a b c : Fin 2,
    ((six23 a.val b.val).getD 5 0+c.val)/10=1 →
    a.val=1 ∧ c.val=1 := by
  decide +kernel

def seven22 (a : Nat) : List Nat := (step 21 [9,5,13,7,8,5,9] a).take 7
def seven23 (a b : Nat) : List Nat := (step 22 (seven22 a) b).take 7

theorem seventh_nine_upper : ∀ b : Fin 2,
    (seven23 1 b.val).getD 6 0≤2 := by
  decide +kernel

def late18 (t a : Nat) : List Nat :=
  (step 17 [10,7,6,8,11,13,17,t] a).take 8
def late19 (t a b : Nat) : List Nat := (step 18 (late18 t a) b).take 8
def late20 (t a b c : Nat) : List Nat := (step 19 (late19 t a b) c).take 8
def late21 (t a b c d : Nat) : List Nat := (step 20 (late20 t a b c) d).take 7

private theorem late_0 : ∀ a b c d : Fin 2,
    (0+a.val)/10=0 →
    ((late19 0 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 0 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_1 : ∀ a b c d : Fin 2,
    (1+a.val)/10=0 →
    ((late19 1 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 1 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_2 : ∀ a b c d : Fin 2,
    (2+a.val)/10=0 →
    ((late19 2 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 2 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_3 : ∀ a b c d : Fin 2,
    (3+a.val)/10=0 →
    ((late19 3 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 3 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_4 : ∀ a b c d : Fin 2,
    (4+a.val)/10=0 →
    ((late19 4 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 4 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_5 : ∀ a b c d : Fin 2,
    (5+a.val)/10=0 →
    ((late19 5 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 5 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_6 : ∀ a b c d : Fin 2,
    (6+a.val)/10=0 →
    ((late19 6 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 6 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_7 : ∀ a b c d : Fin 2,
    (7+a.val)/10=0 →
    ((late19 7 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 7 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_8 : ∀ a b c d : Fin 2,
    (8+a.val)/10=0 →
    ((late19 8 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 8 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

private theorem late_9 : ∀ a b c d : Fin 2,
    (9+a.val)/10=0 →
    ((late19 9 a.val b.val).getD 7 0+c.val)/10=1 →
    (late21 9 a.val b.val c.val d.val).getD 6 0≤9 := by
  decide +kernel

theorem late_exit_upper (t : Fin 19) (a b c d : Fin 2)
    (gate17 : (t.val+a.val)/10=0)
    (gate19 : ((late19 t.val a.val b.val).getD 7 0+c.val)/10=1) :
    (late21 t.val a.val b.val c.val d.val).getD 6 0≤9 := by
  rcases t with ⟨t,ht⟩
  change (t+a.val)/10=0 at gate17
  have ts : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases ts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact late_0 a b c d gate17 gate19
  · exact late_1 a b c d gate17 gate19
  · exact late_2 a b c d gate17 gate19
  · exact late_3 a b c d gate17 gate19
  · exact late_4 a b c d gate17 gate19
  · exact late_5 a b c d gate17 gate19
  · exact late_6 a b c d gate17 gate19
  · exact late_7 a b c d gate17 gate19
  · exact late_8 a b c d gate17 gate19
  · exact late_9 a b c d gate17 gate19

theorem next_without_five (z e g i t : Nat)
    (p : Terminal13SevenTenThirteenNext.NextCases z e g i t) (no5 : t≠5) :
    (t=6 ∨ t=7 ∨ t=8 ∨ t=9) ∧ z+e=1 := by
  rcases p with p | p | p | p <;> omega

#print axioms sixth_ports
#print axioms seventh_nine_upper
#print axioms late_exit_upper
#print axioms next_without_five
end W20ScalarT240.Terminal13SevenTenThirteenNoFive
