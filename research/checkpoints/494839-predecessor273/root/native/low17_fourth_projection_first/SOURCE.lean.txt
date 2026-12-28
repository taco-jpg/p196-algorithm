import P196.W20ScalarT240.Terminal17LowFourthAlgebra

namespace W20ScalarT240.Terminal17LowFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SelectedHighProfile (w a c e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (w=11 ∧ a=0 ∧ c=0 ∧ e=0 ∧
    q18=[1,15,17,2] ∧ q19=[6,7,14,10] ∧
    q20=[12,15,9,1] ∧ q21=[9,5,11]) ∨
  (w=11 ∧ a=1 ∧ c=0 ∧
    q18=[1,15,17,3] ∧ q19=[6,7,14,11] ∧
    q20=[12,15,9,3] ∧ q21=[9,5,13]) ∨
  (w=12 ∧ a=1 ∧ e=1-c ∧
    q18=[1,15,17,5] ∧ q19=[6,7,14,13] ∧
    q20=[12,15,9,7+c] ∧ q21=[9,5,17+c])

theorem profile_high_selected
    (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (profile : Profile k w a b c d e q18 q19 q20 q21)
    (hk : k=1) (choice : w=11 ∨ (w=12 ∧ a=1)) :
    SelectedHighProfile w a c e q18 q19 q20 q21 := by
  rcases profile with p | p | p | p | p | p | p | p | p | p | p | p | p
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact Or.inl p.2
  · exact Or.inr (Or.inl p.2)
  · omega
  · exact Or.inr (Or.inr p.2)
  · omega
  · omega
  · omega
  · omega

theorem profile_high_third_exact
    (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (profile : Profile k w a b c d e q18 q19 q20 q21)
    (hk : k=1) (choice : w=11 ∨ (w=12 ∧ a=1)) :
    q21.getD 2 0=11 ∨ q21.getD 2 0=13 ∨ q21.getD 2 0=17+c := by
  have selected := profile_high_selected k w a b c d e q18 q19 q20 q21 profile hk choice
  rcases selected with p | p | p
  · rcases p with ⟨_,_,_,_,_,_,_,q⟩
    rw [q]
    exact Or.inl rfl
  · rcases p with ⟨_,_,_,_,_,_,q⟩
    rw [q]
    exact Or.inr (Or.inl rfl)
  · rcases p with ⟨_,_,_,_,_,_,q⟩
    rw [q]
    exact Or.inr (Or.inr rfl)

theorem profile_high_third_cover
    (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (profile : Profile k w a b c d e q18 q19 q20 q21)
    (hk : k=1) (choice : w=11 ∨ (w=12 ∧ a=1)) (hc : c≤1) :
    q21.getD 2 0=11 ∨ q21.getD 2 0=13 ∨
    q21.getD 2 0=17 ∨ q21.getD 2 0=18 := by
  have exact_third := profile_high_third_exact k w a b c d e q18 q19 q20 q21 profile hk choice
  omega

theorem profile_high_third_ne_fifteen
    (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (profile : Profile k w a b c d e q18 q19 q20 q21)
    (hk : k=1) (choice : w=11 ∨ (w=12 ∧ a=1)) :
    q21.getD 2 0≠15 := by
  have exact_third := profile_high_third_exact k w a b c d e q18 q19 q20 q21 profile hk choice
  omega

#print axioms profile_high_selected
#print axioms profile_high_third_exact
#print axioms profile_high_third_cover
#print axioms profile_high_third_ne_fifteen
end W20ScalarT240.Terminal17LowFourth
