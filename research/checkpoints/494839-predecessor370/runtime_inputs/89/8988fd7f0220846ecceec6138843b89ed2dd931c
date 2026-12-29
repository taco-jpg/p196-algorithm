import P196.W20ScalarT240.Terminal56SixFifteenEightSeventhAlgebra

namespace W20ScalarT240.Terminal56SixFifteenEightHighFuture
open Terminal76Boundary Terminal56SixFifteenEightSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row60 (t : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 [15,16,14,11,6,sixth59 (sixth58 t.val a.val) b.val] c.val).take 6
def row61 (t : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 t a b c) d.val).take 5

def RawSelection (t a c v x : Nat) : Prop :=
  (t,a,c,v,x)∈[(15,1,1,7,11),(16,0,0,8,12),
    (18,0,0,16,11),(18,0,1,17,12),(18,1,0,18,13)]
def Selection (t a c v x : Nat) : Prop :=
  (t,a,c,v,x)∈[(15,1,1,7,11),(16,0,0,8,12),
    (18,0,0,16,11),(18,0,1,17,12)]

private def Gate (t : Fin 19) (a b c d : Fin 2) : Prop :=
  (t.val+a.val)/10=1 →
  (sixth58 t.val a.val+b.val)/10=1 →
  (sixth59 (sixth58 t.val a.val) b.val+c.val)/10=0 →
  11≤(row61 t a b c d).getD 4 0 →
  RawSelection t.val a.val c.val ((row60 t a b c).getD 5 0)
    ((row61 t a b c d).getD 4 0) ∧
  row60 t a b c=[11,14,10,3,13,(row60 t a b c).getD 5 0] ∧
  row61 t a b c d=[7,6,4,7,(row61 t a b c d).getD 4 0]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (t : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate t a b c d) := by
  unfold Gate RawSelection
  infer_instance

/-- A new two-edge join with the original three actual carry equations. -/
private theorem checked : ∀ t : Fin 19, ∀ a b c d : Fin 2, Gate t a b c d := by
  decide +kernel

theorem certificate (t : Fin 19) (a b c d : Fin 2)
    (first : (t.val+a.val)/10=1)
    (high : (sixth58 t.val a.val+b.val)/10=1)
    (low : (sixth59 (sixth58 t.val a.val) b.val+c.val)/10=0)
    (lower : 11≤(row61 t a b c d).getD 4 0) :
    RawSelection t.val a.val c.val ((row60 t a b c).getD 5 0)
      ((row61 t a b c d).getD 4 0) ∧
    row60 t a b c=[11,14,10,3,13,(row60 t a b c).getD 5 0] ∧
    row61 t a b c d=[7,6,4,7,(row61 t a b c d).getD 4 0] :=
  checked t a b c d first high low lower

theorem eighteen_inverse : ∀ s : Fin 19, ∀ beta : Fin 2,
    sixth57 s.val beta.val=18 → s.val=9 ∧ beta.val=1 := by
  decide +kernel

theorem selected_of_raw (t a c v x : Nat)
    (raw : RawSelection t a c v x) (port : t=18 → a=0) :
    Selection t a c v x := by
  simp only [RawSelection,List.mem_cons,List.not_mem_nil,or_false] at raw
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false]
  rcases raw with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · have ht : t=18 := congrArg (fun p : Nat×Nat×Nat×Nat×Nat => p.1) h
    have ha : a=1 := congrArg (fun p : Nat×Nat×Nat×Nat×Nat => p.2.1) h
    exact False.elim (Nat.noConfusion (ha.symm.trans (port ht)))

#print axioms certificate
#print axioms eighteen_inverse
#print axioms selected_of_raw
end W20ScalarT240.Terminal56SixFifteenEightHighFuture
