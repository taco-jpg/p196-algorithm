import P196.W20ScalarT240.Terminal13SevenTenThirteenFourteenNinthAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row24 (t a b c : Nat) : List Nat :=
  (step 23 (Terminal13SevenTenThirteenFourteenNinth.late23 t a b) c).take 8
def row25 (t a b c d : Nat) : List Nat := (step 24 (row24 t a b c) d).take 7

def ReturnCases (t a b c e z : Nat) : Prop :=
  (t=4 ∧ a=1 ∧ b=1 ∧ c=0 ∧ e=1 ∧ z=9) ∨
  (t=5 ∧ a=0 ∧ z=11+c)

private noncomputable instance (t a b c e z : Nat) :
    Decidable (ReturnCases t a b c e z) := by
  unfold ReturnCases
  infer_instance

theorem four22_row :
    Terminal13SevenTenThirteenFourteenNinth.late22 4 1=
      [18,11,6,15,16,12,14,9] := by
  rfl

private theorem return_four : ∀ b c d e : Fin 2,
    b.val+c.val=1 →
    ((row25 4 1 b.val c.val d.val).getD 6 0+e.val)/10=1 →
    ReturnCases 4 1 b.val c.val e.val ((row25 4 1 b.val c.val d.val).getD 6 0) := by
  decide +kernel

private theorem return_five : ∀ b c d e : Fin 2,
    ((row25 5 0 b.val c.val d.val).getD 6 0+e.val)/10=1 →
    ReturnCases 5 0 b.val c.val e.val ((row25 5 0 b.val c.val d.val).getD 6 0) := by
  decide +kernel

theorem return_certificate (t : Nat) (a b c d e : Fin 2)
    (ports : (t=4 ∧ a.val=1) ∨ (t=5 ∧ a.val=0))
    (opposite : t=4 → b.val+c.val=1)
    (gate25 : ((row25 t a.val b.val c.val d.val).getD 6 0+e.val)/10=1) :
    ReturnCases t a.val b.val c.val e.val ((row25 t a.val b.val c.val d.val).getD 6 0) := by
  rcases ports with h | h
  · have opp:=opposite h.1
    simpa only [h.1,h.2] using return_four b c d e opp
      (by simpa only [h.1,h.2] using gate25)
  · simpa only [h.1,h.2] using return_five b c d e
      (by simpa only [h.1,h.2] using gate25)

theorem return_rows : ∀ t : Fin 19, ∀ a b c d e : Fin 2,
    ReturnCases t.val a.val b.val c.val e.val ((row25 t.val a.val b.val c.val d.val).getD 6 0) →
    (t.val=4 → row24 t.val a.val b.val c.val=[14,3,18,5,8,1,17,10] ∧
      row25 t.val a.val b.val c.val d.val=[8,12,14,13,9,9,9]) ∧
    (t.val=5 → row24 t.val a.val b.val c.val=[14,3,18,5,8,1,17,12+c.val] ∧
      row25 t.val a.val b.val c.val d.val=[8,12,14,13,9,9,11+c.val]) := by
  intro t a b c d e h
  rcases h with h | h
  · have dd:=d.isLt
    have dcases : d.val=0 ∨ d.val=1 := by omega
    constructor
    · intro _
      rcases dcases with hd | hd <;>
        simp only [h.1,h.2.1,h.2.2.1,h.2.2.2.1,hd] <;> constructor <;> rfl
    · intro ht
      omega
  · have bb:=b.isLt
    have cc:=c.isLt
    have dd:=d.isLt
    have bc : b.val=0 ∨ b.val=1 := by omega
    have ccases : c.val=0 ∨ c.val=1 := by omega
    have dc : d.val=0 ∨ d.val=1 := by omega
    constructor
    · intro ht
      omega
    · intro _
      rcases bc with hb | hb <;> rcases ccases with hc | hc <;> rcases dc with hd | hd <;>
        simp only [h.1,h.2.1,hb,hc,hd] <;> constructor <;> rfl

theorem return_values (t a b c e z : Nat) (hc : c≤1) (h : ReturnCases t a b c e z) :
    (z=9 ∧ e=1) ∨ z=11 ∨ z=12 := by
  rcases h with h | h
  · exact Or.inl ⟨h.2.2.2.2.2,h.2.2.2.2.1⟩
  · have zz:=h.2.2
    have cc : c=0 ∨ c=1 := by omega
    rcases cc with hc0 | hc1
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

#print axioms four22_row
#print axioms return_certificate
#print axioms return_rows
#print axioms return_values
end W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturn
