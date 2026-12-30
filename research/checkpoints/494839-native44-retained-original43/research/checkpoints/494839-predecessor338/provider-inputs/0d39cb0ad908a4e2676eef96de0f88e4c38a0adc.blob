import P196.W20ScalarT240.Terminal13SevenNineSeventhAlgebra
import P196.W20ScalarT240.Terminal17TenSeventhTrapAlgebra

namespace W20ScalarT240.Terminal13SevenNineTenNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Selected (y a : Nat) : Prop :=
  (y=4 ∧ a=0) ∨ (y=8 ∧ a=1) ∨ (y=9 ∧ a=0)

def LowSelected (y a : Nat) : Prop :=
  (y=8 ∧ a=1) ∨ (y=9 ∧ a=0)

def Gate (y : Fin 10) (a b c : Fin 2) : Prop :=
  (y.val+a.val)/10=0 →
  ((Terminal17TenSeventhTrap.row19 y.val a b).getD 6 0+c.val)/10=1 →
  (y.val=3 ∧ a.val=1) ∨ (y.val=4 ∧ a.val=0) ∨
    y.val=8 ∨ (y.val=9 ∧ a.val=0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 10) (a b c : Fin 2) :
    Decidable (Gate y a b c) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ y : Fin 10, ∀ a b c : Fin 2,
    Gate y a b c := by
  decide +kernel

theorem later_cover (y : Fin 10) (a b c : Fin 2)
    (gate17 : (y.val+a.val)/10=0)
    (gate19 : ((Terminal17TenSeventhTrap.row19 y.val a b).getD 6 0+c.val)/10=1)
    (no_three : y.val≠3) (eight_one : y.val=8 → a.val=1) :
    Selected y.val a.val := by
  rcases checked y a b c gate17 gate19 with h | h | h | h
  · exact False.elim (no_three h.1)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h,eight_one h⟩)
  · exact Or.inr (Or.inr h)

theorem source16_row : ∀ b : Fin 2,
    Terminal13SevenNineSeventh.row16 (16 : Fin 19) 0 b 0 =
      [17,2,14,1,7,13,6] := by
  decide +kernel

theorem source18_row : ∀ b : Fin 2,
    Terminal13SevenNineSeventh.row16 (18 : Fin 19) 0 b 1 =
      [17,2,14,1,7,13,15] := by
  decide +kernel

/-- The same phase16 source has seventh coefficient6 or15. Its moving
image has seventh coefficient at least5, with the eighth inlet separate. -/
theorem moving16_lower : ∀ i : Fin 2, ∀ z : Fin 19, ∀ d : Fin 2,
    5≤(step 16 [17,2,14,1,7,13,6+9*i.val,z.val] d.val).getD 6 0 := by
  decide +kernel

theorem remove_four (y a : Nat) (h : Selected y a) (lower : 5≤y) :
    LowSelected y a := by
  rcases h with h | h | h
  · have impossible : y=4 := h.1
    omega
  · exact Or.inl h
  · exact Or.inr h

theorem reverse_digit_nine (y a : Nat) (h : LowSelected y a) :
    (y+a)%10=9 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

#print axioms later_cover
#print axioms source16_row
#print axioms source18_row
#print axioms moving16_lower
#print axioms remove_four
#print axioms reverse_digit_nine
end W20ScalarT240.Terminal13SevenNineTenNext
