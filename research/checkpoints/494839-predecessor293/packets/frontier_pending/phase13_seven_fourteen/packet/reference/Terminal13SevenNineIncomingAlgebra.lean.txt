import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13SevenNineIncoming
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source12 (k j i : Fin 2) (p q r : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,q,r]

def image13 (k j i : Fin 2) (p q r d : Nat) : List Nat :=
  (step 12 (source12 k j i p q r) d).take 7

private theorem bit_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by
  decide +kernel

/-- Three adjacent actual output coefficients of the moving phase12 edge. -/
theorem image_values (k j i : Fin 2) (p q r d : Nat) :
    (image13 k j i p q r d).getD 4 0=
      (p+i.val)%10+(3+9*i.val+(p+(q+(r+d)/10)/10)/10)%10 ∧
    (image13 k j i p q r d).getD 5 0=
      (q+(p+i.val)/10)%10+(p+(q+(r+d)/10)/10)%10 ∧
    (image13 k j i p q r d).getD 6 0=
      (r+(q+(p+i.val)/10)/10)%10+(q+(r+d)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

private def SixthGate (i : Fin 2) (p : Fin 19) (b : Fin 2) : Prop :=
  (p.val+i.val)%10+(3+9*i.val+(p.val+b.val)/10)%10=7 →
    p.val=4 ∨ p.val=13

private instance (i : Fin 2) (p : Fin 19) (b : Fin 2) :
    Decidable (SixthGate i p b) := by
  unfold SixthGate
  infer_instance

private theorem sixth_checked : ∀ i : Fin 2, ∀ p : Fin 19, ∀ b : Fin 2,
    SixthGate i p b := by
  decide +kernel

theorem sixth_cases (i : Fin 2) (p : Fin 19) (b : Fin 2)
    (h : (p.val+i.val)%10+(3+9*i.val+(p.val+b.val)/10)%10=7) :
    p.val=4 ∨ p.val=13 :=
  sixth_checked i p b h

private def SeventhGate (t i : Fin 2) (q : Fin 19) (b c : Fin 2) : Prop :=
  b.val=(q.val+c.val)/10 →
  (q.val+(4+9*t.val+i.val)/10)%10+(4+9*t.val+b.val)%10=9 →
    q.val=5 ∨ q.val=14

private instance (t i : Fin 2) (q : Fin 19) (b c : Fin 2) :
    Decidable (SeventhGate t i q b c) := by
  unfold SeventhGate
  infer_instance

private theorem seventh_checked : ∀ t i : Fin 2, ∀ q : Fin 19,
    ∀ b c : Fin 2, SeventhGate t i q b c := by
  decide +kernel

theorem seventh_cases (i : Fin 2) (p q : Fin 19) (b c : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (cut6 : b.val=(q.val+c.val)/10)
    (h : (q.val+(p.val+i.val)/10)%10+(p.val+b.val)%10=9) :
    q.val=5 ∨ q.val=14 := by
  rcases hp with hp | hp
  · have input : (q.val+(4+9*(0 : Fin 2).val+i.val)/10)%10+
        (4+9*(0 : Fin 2).val+b.val)%10=9 := by
      simpa only [hp] using h
    exact seventh_checked 0 i q b c cut6 input
  · have input : (q.val+(4+9*(1 : Fin 2).val+i.val)/10)%10+
        (4+9*(1 : Fin 2).val+b.val)%10=9 := by
      simpa only [hp] using h
    exact seventh_checked 1 i q b c cut6 input

theorem seventh_high_digit_upper (q c : Nat) (hc : c≤1)
    (hq : q=5 ∨ q=14) : (q+c)%10≤6 := by
  rcases hq with rfl | rfl <;> omega

/-- The cut6 and cut7 premises are separate consecutive reverse-carry
recurrences of the same phase12 word. No cut is chosen independently. -/
theorem incoming_upper (k j i : Fin 2) (p q r : Fin 19) (b c d : Fin 2)
    (cut6 : b.val=(q.val+c.val)/10)
    (cut7 : c.val=(r.val+d.val)/10)
    (five : (image13 k j i p.val q.val r.val d.val).getD 4 0=7)
    (six : (image13 k j i p.val q.val r.val d.val).getD 5 0=9) :
    (p.val=4 ∨ p.val=13) ∧ (q.val=5 ∨ q.val=14) ∧
      (image13 k j i p.val q.val r.val d.val).getD 6 0≤15 := by
  have values := image_values k j i p.val q.val r.val d.val
  rw [←cut7,←cut6] at values
  have pp := sixth_cases i p b (values.1.symm.trans five)
  have qq := seventh_cases i p q b c pp cut6 (values.2.1.symm.trans six)
  refine ⟨pp,qq,?_⟩
  rw [values.2.2]
  exact Nat.add_le_add
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10)))
    (seventh_high_digit_upper q.val c.val (Nat.le_of_lt_succ c.isLt) qq)

#print axioms image_values
#print axioms sixth_cases
#print axioms seventh_cases
#print axioms seventh_high_digit_upper
#print axioms incoming_upper
end W20ScalarT240.Terminal13SevenNineIncoming
