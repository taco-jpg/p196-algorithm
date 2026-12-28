import P196.W20ScalarT240.Terminal13SevenNineIncomingAlgebra
import P196.W20ScalarT240.Terminal13FifteenFourteenColumnAlgebra

namespace W20ScalarT240.Terminal13FifteenFourteenIncoming
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def DigitGate (t i : Fin 2) (q : Fin 19) (b c : Fin 2) : Prop :=
  b.val=(q.val+c.val)/10 →
  (q.val+(9+9*t.val+i.val)/10)%10+(9+9*t.val+b.val)%10=18 →
  8≤(q.val+c.val)%10

private noncomputable instance (t i : Fin 2) (q : Fin 19) (b c : Fin 2) :
    Decidable (DigitGate t i q b c) := by
  unfold DigitGate
  infer_instance

private theorem digit_finite : ∀ t i : Fin 2, ∀ q : Fin 19, ∀ b c : Fin 2,
    DigitGate t i q b c := by
  decide +kernel

/-- The input phase12 sixth is9/18. Its adjacent actual cuts and the
output sixth18 force the next reflected digit to be at least8. -/
theorem incoming_seven_lower (k j i t : Fin 2) (q r : Fin 19) (b c d : Fin 2)
    (cut6 : b.val=(q.val+c.val)/10)
    (cut7 : c.val=(r.val+d.val)/10)
    (six : (Terminal13SevenNineIncoming.image13 k j i
      (9+9*t.val) q.val r.val d.val).getD 5 0=18) :
    8≤(Terminal13SevenNineIncoming.image13 k j i
      (9+9*t.val) q.val r.val d.val).getD 6 0 := by
  have values := Terminal13SevenNineIncoming.image_values
    k j i (9+9*t.val) q.val r.val d.val
  rw [←cut7,←cut6] at values
  have high := digit_finite t i q b c cut6 (values.2.1.symm.trans six)
  rw [values.2.2]
  exact Nat.le_trans high (Nat.le_add_left _ _)

def row14 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,12,18,9,x.val] a.val).take 8

def row15 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (row14 x a) b.val).take 8

private def EntryGate (z : Fin 19) (u v : Fin 2) : Prop :=
  (z.val+u.val)/10=1 →
  (Terminal13FifteenFourteenColumn.incoming17 z u v).getD 6 0=13 →
  (z.val=13 ∧ u.val=0) ∨ (z.val=17 ∧ u.val=1)

private noncomputable instance (z : Fin 19) (u v : Fin 2) :
    Decidable (EntryGate z u v) := by
  unfold EntryGate
  infer_instance

private theorem entry_finite : ∀ z : Fin 19, ∀ u v : Fin 2,
    EntryGate z u v := by
  decide +kernel

theorem incoming_fifteen_selection (z : Fin 19) (u v : Fin 2)
    (gate : (z.val+u.val)/10=1)
    (value : (Terminal13FifteenFourteenColumn.incoming17 z u v).getD 6 0=13) :
    ∃ j : Fin 2, z.val=13+4*j.val ∧ u.val=j.val := by
  rcases entry_finite z u v gate value with h | h
  · exact ⟨0,h.1,h.2⟩
  · exact ⟨1,h.1,h.2⟩

def Profile (j x a : Nat) (q14 q15 : List Nat) : Prop :=
  x=1+2*j ∧ a=0 ∧
  q14=[17,12,12,17,5,17,9,3+4*j] ∧
  q15=[8,11,6,11,13,13,7,13+4*j]

private noncomputable instance (j x a : Nat) (q14 q15 : List Nat) :
    Decidable (Profile j x a q14 q15) := by
  unfold Profile
  infer_instance

private def PredecessorGate (j : Fin 2) (x : Fin 19) (a b : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((row14 x a).getD 7 0+b.val)/10=0 →
  (row15 x a b).getD 7 0=13+4*j.val →
  Profile j.val x.val a.val (row14 x a) (row15 x a b)

private noncomputable instance (j : Fin 2) (x : Fin 19) (a b : Fin 2) :
    Decidable (PredecessorGate j x a b) := by
  unfold PredecessorGate
  infer_instance

private theorem predecessor_finite : ∀ j : Fin 2, ∀ x : Fin 19, ∀ a b : Fin 2,
    PredecessorGate j x a b := by
  decide +kernel

theorem predecessor_certificate (j : Fin 2) (x : Fin 19) (a b : Fin 2)
    (gate13 : (x.val+a.val)/10=0)
    (gate14 : ((row14 x a).getD 7 0+b.val)/10=0)
    (value15 : (row15 x a b).getD 7 0=13+4*j.val) :
    Profile j.val x.val a.val (row14 x a) (row15 x a b) :=
  predecessor_finite j x a b gate13 gate14 value15

#print axioms incoming_seven_lower
#print axioms incoming_fifteen_selection
#print axioms predecessor_certificate
end W20ScalarT240.Terminal13FifteenFourteenIncoming
