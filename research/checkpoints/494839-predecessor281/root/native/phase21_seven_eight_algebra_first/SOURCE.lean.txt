import P196.W20ScalarT240.Terminal25OtherFourthAlgebra

namespace W20ScalarT240.Terminal21SevenEight
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 : List Nat := (step 21 [9,5,13,7,8] 1).take 5
def row23 (f : Fin 2) : List Nat := (step 22 row22 f.val).take 5
def row24 (f g : Fin 2) : List Nat := (step 23 (row23 f) g.val).take 5
def row25 (f g h : Fin 2) : List Nat := (step 24 (row24 f g) h.val).take 4

def FourthPairs (x a : Nat) : Prop :=
  (x=11 ∧ a=0) ∨ (x=13 ∧ a=0) ∨ (x=13 ∧ a=1) ∨
  (x=15 ∧ a=1) ∨ (x=17 ∧ a=1) ∨ (x=18 ∧ a=0)

theorem profile_pairs (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 x a c d h q26 q27 q28 q29) :
    FourthPairs x a := by
  rcases p with p | p
  · rcases p.2.2 with s | s | s | s | s | s
    · exact Or.inl ⟨s.1,s.2.1⟩
    · exact Or.inr (Or.inl ⟨s.1,s.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s.1,s.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s.1,s.2.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s.1,s.2.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s.1,s.2.1⟩))))
  · have distinct : (14 : Nat)≠15 := by decide
    exact (distinct p.1).elim

theorem row25_shape : ∀ f g h : Fin 2,
    row25 f g h=[8,12,14,(row25 f g h).getD 3 0] := by
  decide +kernel

theorem certificate : ∀ f g h j : Fin 2,
    FourthPairs ((row25 f g h).getD 3 0) j.val →
    g.val=0 ∧ h.val=1 ∧ j.val=1 ∧
    row24 f g=[14,3,18,5,9] ∧ row25 f g h=[8,12,14,15] := by
  unfold FourthPairs
  decide +kernel

#print axioms profile_pairs
#print axioms row25_shape
#print axioms certificate
end W20ScalarT240.Terminal21SevenEight
