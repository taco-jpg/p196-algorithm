import P196.W20ScalarT240.Terminal73WholeIncomingDefs

/-! Explicit paths in the generic three-row interior relation. These are
projection witnesses, not caps witnesses. No claim about P196 is made. -/
namespace W20ScalarT240.Terminal5ThreeNineRelaxedTail
open Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false

def entry : State := ⟨0,1,0,0,1,1,9⟩
def end0 : State := ⟨0,0,0,0,1,1,8⟩
def end80 : State := ⟨1,1,1,1,1,1,5⟩
def end160 : State := ⟨1,1,0,0,0,0,2⟩

def ScalarEnd (base : Nat) (s : State) : Prop :=
  s.loA=scalarCarry (base+5) ∧ s.hiA=scalarCarry (base+5) ∧
  s.loB=scalarCarry (base+6) ∧ s.hiB=scalarCarry (base+6) ∧
  s.loC=scalarCarry (base+7) ∧ s.hiC=scalarCarry (base+7) ∧
  scalarDigit (base+6)+s.prevB=scalar (base+7) ∧
  2*scalarDigit (base+5)=scalar (base+6)

instance (s r : State) (x y z : Nat) : Decidable (Column s r x y z) := by
  unfold Column Bounded
  infer_instance

instance (base : Nat) (s : State) : Decidable (ScalarEnd base s) := by
  unfold ScalarEnd
  infer_instance

inductive Walk : Nat → State → State → Prop where
  | nil (s : State) : Walk 0 s s
  | cons {n : Nat} {s r z : State} (x y v : Nat)
      (edge : Column s r x y v) (rest : Walk n r z) : Walk (n+1) s z

theorem entry_loop : Column entry entry 9 9 18 := by decide

theorem three_to_zero : Walk 3 entry end0 := by
  apply Walk.cons 10 0 9 (r:=⟨1,0,0,0,1,1,0⟩) (by decide)
  apply Walk.cons 4 9 9 (r:=⟨0,0,0,0,1,1,9⟩) (by decide)
  exact Walk.cons 4 8 17 (by decide) (Walk.nil end0)

theorem two_to_eighty : Walk 2 entry end80 := by
  apply Walk.cons 12 5 14 (r:=⟨1,1,0,1,1,1,6⟩) (by decide)
  exact Walk.cons 16 14 10 (by decide) (Walk.nil end80)

theorem two_to_one_sixty : Walk 2 entry end160 := by
  apply Walk.cons 10 1 10 (r:=⟨1,1,0,0,1,0,1⟩) (by decide)
  exact Walk.cons 10 2 3 (by decide) (Walk.nil end160)

theorem scalar_end_zero : ScalarEnd 0 end0 := by decide
theorem scalar_end_eighty : ScalarEnd 80 end80 := by decide
theorem scalar_end_one_sixty : ScalarEnd 160 end160 := by decide

theorem pad_entry (n k : Nat) (z : State) (h : Walk n entry z) :
    Walk (n+k) entry z := by
  induction k with
  | zero => exact h
  | succ k ih => exact Walk.cons 9 9 18 entry_loop ih

/-- Every length at least three has a path to the correct scalar endpoint
for each allowed base. Further temporal rows are absent from this projection. -/
theorem all_three_scalar_endpoints (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (n : Nat) (hn : 3≤n) :
    ∃ s : State, Walk n entry s ∧ ScalarEnd base s := by
  have length : 3+(n-3)=n := by omega
  rcases hb with rfl | rfl | rfl
  · refine ⟨end0,?_,scalar_end_zero⟩
    simpa only [length] using pad_entry 3 (n-3) end0 three_to_zero
  · refine ⟨end80,?_,scalar_end_eighty⟩
    have h : Walk 3 entry end80 := Walk.cons 9 9 18 entry_loop two_to_eighty
    simpa only [length] using pad_entry 3 (n-3) end80 h
  · refine ⟨end160,?_,scalar_end_one_sixty⟩
    have h : Walk 3 entry end160 := Walk.cons 9 9 18 entry_loop two_to_one_sixty
    simpa only [length] using pad_entry 3 (n-3) end160 h

#print axioms entry_loop
#print axioms three_to_zero
#print axioms two_to_eighty
#print axioms two_to_one_sixty
#print axioms scalar_end_zero
#print axioms scalar_end_eighty
#print axioms scalar_end_one_sixty
#print axioms pad_entry
#print axioms all_three_scalar_endpoints
end W20ScalarT240.Terminal5ThreeNineRelaxedTail
