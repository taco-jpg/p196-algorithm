import P196.W20ScalarT240.Terminal13LowFifthAlgebra

namespace W20ScalarT240.Terminal11LowSixth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def prefix11 (k j : Nat) : List Nat :=
  [1,7,5*k,10*(1-k)+(if j<2 then 2 else 7),[11,15+k,1,5+k].getD j 0]

def prefix12 (k j : Nat) : List Nat :=
  [3,14,1+9*k,(if j<2 then 5 else 14),(if j=0 ∨ j=2 then 3 else 12)]

def sourceCut (k j : Nat) : Nat := if j=0 ∨ j=2 then k else 1-k

def row12 (k : Fin 2) (j : Fin 4) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 11 (prefix11 k.val j.val ++ [z.val]) a.val).take 6

def row13 (k : Fin 2) (j : Fin 4) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 12 (row12 k j z a) b.val).take 5

def HighSourceCover (k j z a : Nat) : Prop :=
  (k=0 ∧ j=0 ∧ ((z=4 ∧ a=0) ∨ (z=8 ∧ a=1) ∨ (z=9 ∧ a=0))) ∨
  (k=0 ∧ j=1 ∧ z=18 ∧ a=1) ∨
  (k=0 ∧ j=2 ∧ ((z=4 ∧ a=1) ∨ (z=9 ∧ a=0))) ∨
  (k=1 ∧ j=0 ∧ ((z=14 ∧ a=0) ∨ (z=18 ∧ a=1))) ∨
  (k=1 ∧ j=1 ∧ z=8 ∧ a=1) ∨
  (k=1 ∧ j=2 ∧ ((z=9 ∧ a=1) ∨ (z=14 ∧ a=1))) ∨
  (k=1 ∧ j=3 ∧ z=9 ∧ a=0)

def HighTailProfile (k j b c : Nat) (q12 q13 : List Nat) : Prop :=
  (q12=prefix12 k j ++ [9] ∧ b=0 ∧ c=1 ∧ q13=[8,6,6,8,12]) ∨
  (q12=prefix12 k j ++ [9] ∧ b=1 ∧ c=0 ∧ q13=[8,6,6,8,13]) ∨
  (q12=prefix12 k j ++ [18] ∧ c=1 ∧ q13=[8,6,6,8,12])

def HighProfile (k j z a b c : Nat) (q12 q13 : List Nat) : Prop :=
  HighSourceCover k j z a ∧ HighTailProfile k j b c q12 q13

private instance (v c : Nat) : Decidable (Terminal13LowFifth.FifthCover 1 v c) := by
  unfold Terminal13LowFifth.FifthCover
  infer_instance

private instance (k j z a : Nat) : Decidable (HighSourceCover k j z a) := by
  unfold HighSourceCover
  exact (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance) (by infer_instance)))))))

private instance (k j b c : Nat) (q12 q13 : List Nat) :
    Decidable (HighTailProfile k j b c q12 q13) := by
  unfold HighTailProfile
  infer_instance

private instance (k j z a b c : Nat) (q12 q13 : List Nat) :
    Decidable (HighProfile k j z a b c q12 q13) := by
  unfold HighProfile
  infer_instance

def Gate (k : Fin 2) (j : Fin 4) (z : Fin 19) (a b c : Fin 2) : Prop :=
  (z.val+a.val)/10=sourceCut k.val j.val →
  Terminal13LowFifth.FifthCover 1 ((row13 k j z a b).getD 4 0) c.val →
  HighProfile k.val j.val z.val a.val b.val c.val (row12 k j z a) (row13 k j z a b)

private noncomputable instance (k : Fin 2) (j : Fin 4) (z : Fin 19) (a b c : Fin 2) :
    Decidable (Gate k j z a b c) := by
  unfold Gate
  infer_instance

private theorem gate0 : ∀ j : Fin 4, ∀ z : Fin 19, ∀ a b c : Fin 2,
    Gate 0 j z a b c := by decide +kernel

private theorem gate1 : ∀ j : Fin 4, ∀ z : Fin 19, ∀ a b c : Fin 2,
    Gate 1 j z a b c := by decide +kernel

private theorem bit_cases : ∀ k : Fin 2, k=0 ∨ k=1 := by decide +kernel

theorem high_certificate (k : Fin 2) (j : Fin 4) (z : Fin 19) (a b c : Fin 2)
    (cut11 : (z.val+a.val)/10=sourceCut k.val j.val)
    (cover13 : Terminal13LowFifth.FifthCover 1 ((row13 k j z a b).getD 4 0) c.val) :
    HighProfile k.val j.val z.val a.val b.val c.val (row12 k j z a) (row13 k j z a b) := by
  rcases bit_cases k with rfl | rfl
  · exact gate0 j z a b c cut11 cover13
  · exact gate1 j z a b c cut11 cover13

theorem high_tail_thirteen (k j b c : Nat) (q12 q13 : List Nat)
    (p : HighTailProfile k j b c q12 q13) :
    (q13=[8,6,6,8,12] ∧ c=1) ∨ (q13=[8,6,6,8,13] ∧ c=0) := by
  rcases p with p | p | p
  · exact Or.inl ⟨p.2.2.2,p.2.2.1⟩
  · exact Or.inr ⟨p.2.2.2,p.2.2.1⟩
  · exact Or.inl ⟨p.2.2,p.2.1⟩

#print axioms high_certificate
#print axioms high_tail_thirteen
end W20ScalarT240.Terminal11LowSixth
