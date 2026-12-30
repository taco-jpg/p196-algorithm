import P196.W20ScalarT240.Terminal57NineThirdAlgebra

namespace W20ScalarT240.Terminal57NineComplete
open Terminal76Boundary Terminal57NineThird
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The four coordinates are third57, actual57cut3, actual59cut3,
and second61. The actual58 and60 cut3 witnesses remain independent. -/
def Selection (x a c y : Nat) : Prop :=
  (x,a,c,y)∈[(0,1,0,6),(1,0,0,8),(2,1,1,6),(3,0,1,8),
    (5,0,0,6),(5,1,0,8),(7,0,1,6),(7,1,1,8)]

def InitialSelection (x a c d y : Nat) : Prop :=
  Selection x a c y ∨
  (((x=2 ∧ a=1) ∨ (x=7 ∧ a=0)) ∧ c=0 ∧ d=0 ∧ y=4)

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (row58 x a).getD 0 0=16 →
  (row59 x a b).getD 0 0=15 →
  (row60 x a b c).getD 0 0=11 →
  (row61 x a b c d).getD 0 0=7 →
  (row61 x a b c d).getD 1 0∈[1,4,6,8] →
  InitialSelection x.val a.val c.val d.val ((row61 x a b c d).getD 1 0) ∧
  (x.val+a.val)/10=0 ∧
  ((row59 x a b).getD 2 0+c.val)/10=1 ∧
  ((row61 x a b c d).getD 1 0=4 →
    row60 x a b c=[11,14,9] ∧ d.val=0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate InitialSelection Selection
  infer_instance

/-- This is the new complete Fin19 source domain, with four separate bits.
The older certificate is restricted to third57 in 7..10 and is not replayed. -/
private theorem finite_gate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate x a b c d := by
  decide +kernel

theorem certificate (x : Fin 19) (a b c d : Fin 2)
    (h58 : (row58 x a).getD 0 0=16)
    (h59 : (row59 x a b).getD 0 0=15)
    (h60 : (row60 x a b c).getD 0 0=11)
    (h61 : (row61 x a b c d).getD 0 0=7)
    (hy : (row61 x a b c d).getD 1 0∈[1,4,6,8]) :
    InitialSelection x.val a.val c.val d.val ((row61 x a b c d).getD 1 0) ∧
    (x.val+a.val)/10=0 ∧
    ((row59 x a b).getD 2 0+c.val)/10=1 ∧
    ((row61 x a b c d).getD 1 0=4 →
      row60 x a b c=[11,14,9] ∧ d.val=0) :=
  finite_gate x a b c d h58 h59 h60 h61 hy

theorem selection_of_not_four (x a c d y : Nat)
    (h : InitialSelection x a c d y) (hy : y≠4) : Selection x a c y := by
  rcases h with h | h
  · exact h
  · exact False.elim (hy h.2.2.2)

theorem selected_values (x a c y : Nat) (h : Selection x a c y) :
    x∈[0,1,2,3,5,7] ∧ y∈[6,8] := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> simp

/-- This one-column identity will be attached to the actual phase60 edge.
The quotient hypothesis is the same row's cut3-to-cut4 recurrence. -/
theorem moving_sixty_lower (w e : Nat) (h : (w+e)/10=0) :
    9≤(step 60 [11,14,9,w] e).getD 2 0 := by
  change 9≤(w+1)%10+(9+(w+e)/10)%10
  rw [h]
  omega

#print axioms certificate
#print axioms selection_of_not_four
#print axioms selected_values
#print axioms moving_sixty_lower
end W20ScalarT240.Terminal57NineComplete
