import P196.W20ScalarT240.Terminal33TripleFutureAlgebra

namespace W20ScalarT240.Terminal25ZeroZeroFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def LatePair (x a : Nat) : Prop :=
  ((x=2 ∨ x=3) ∧ a=0) ∨ ((x=4 ∨ x=6 ∨ x=7) ∧ a=1) ∨ (x=9 ∧ a=0)

theorem late_ports (x a c h : Nat) (q35 q36 q37 : List Nat)
    (p : Terminal33TripleFuture.TailProfile 0 1 x a c h q35 q36 q37) :
    LatePair x a := by
  rcases p with p | p | p | p | p | p
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · exact False.elim (Nat.one_ne_zero p.1)
  · rcases p.2.2.2.1 with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · exact Or.inl ⟨Or.inl hx,ha⟩
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inl hx),ha⟩)
  · rcases p.2.2.2.1 with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · exact Or.inl ⟨Or.inr hx,ha⟩
    · exact Or.inr (Or.inl ⟨Or.inr (Or.inr hx),ha⟩)
  · rcases p.2.2.2.2.1 with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · exact Or.inr (Or.inl ⟨Or.inl hx,ha⟩)
    · exact Or.inr (Or.inr ⟨hx,ha⟩)

def row30 (i : Fin 4) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12,14,6+i.val] a.val).take 5
def row31 (i : Fin 4) (a b : Fin 2) : List Nat :=
  (step 30 (row30 i a) b.val).take 5
def row32 (i : Fin 4) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 i a b) c.val).take 5
def row33 (i : Fin 4) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 i a b c) d.val).take 4

def Selected (p a z e : Nat) : Prop :=
  (p=6 ∧ a=0 ∧ z∈[11,12]) ∨
  (p=7 ∧ a=1 ∧ z=9 ∧ e=1) ∨
  (p=8 ∧ a=0 ∧ z∈[10,11]) ∨
  (p=8 ∧ a=1 ∧ z∈[12,13])

private def Gate (i : Fin 4) (a b c d e : Fin 2) : Prop :=
  ((row31 i a b).getD 3 0+((row31 i a b).getD 4 0+c.val)/10)/10=1 →
  (row33 i a b c d).take 2=[10,3] →
  LatePair ((row33 i a b c d).getD 2 0) (((row33 i a b c d).getD 3 0+e.val)/10) →
  (row33 i a b c d).take 3=[10,3,6] ∧
  ((row33 i a b c d).getD 3 0+e.val)/10=1 ∧
  Selected (6+i.val) a.val ((row33 i a b c d).getD 3 0) e.val

private noncomputable instance (i : Fin 4) (a b c d e : Fin 2) :
    Decidable (Gate i a b c d e) := by
  unfold Gate LatePair Selected
  infer_instance

private theorem checked : ∀ i : Fin 4, ∀ a b c d e : Fin 2,
    Gate i a b c d e := by decide +kernel

theorem certificate (i : Fin 4) (a b c d e : Fin 2)
    (gate31 : ((row31 i a b).getD 3 0+((row31 i a b).getD 4 0+c.val)/10)/10=1)
    (pair33 : (row33 i a b c d).take 2=[10,3])
    (late : LatePair ((row33 i a b c d).getD 2 0)
      (((row33 i a b c d).getD 3 0+e.val)/10)) :
    (row33 i a b c d).take 3=[10,3,6] ∧
    ((row33 i a b c d).getD 3 0+e.val)/10=1 ∧
    Selected (6+i.val) a.val ((row33 i a b c d).getD 3 0) e.val :=
  checked i a b c d e gate31 pair33 late

theorem source_values (p a z e : Nat) (h : Selected p a z e) : p∈[6,7,8] := by
  rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> simp

theorem seven_bridge (p a z e : Nat) (h : Selected p a z e) (hp : p=7) :
    a=1 ∧ z=9 ∧ e=1 := by
  rcases h with ⟨hh,_,_⟩ | ⟨_,ha,hz,he⟩ | ⟨hh,_,_⟩ | ⟨hh,_,_⟩
  · omega
  · exact ⟨ha,hz,he⟩
  · omega
  · omega

#print axioms late_ports
#print axioms certificate
#print axioms source_values
#print axioms seven_bridge
end W20ScalarT240.Terminal25ZeroZeroFuture
