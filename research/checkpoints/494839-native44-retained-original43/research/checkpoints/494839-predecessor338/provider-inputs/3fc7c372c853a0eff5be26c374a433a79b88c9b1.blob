import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25ZeroSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def six26 (x : Nat) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,0,x] a.val).take 6
def six27 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 26 (six26 x a) b.val).take 6
def six28 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 27 (six27 x a b) c.val).take 6
def five29 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 28 (six28 x a b c) d.val).take 5

/-- All four input cut-six carries remain independent. The final field in
each arm records the actual phase28 cut-five quotient. -/
def Rows (x a b c d : Nat) (q26 q27 q28 q29 : List Nat) : Prop :=
  (x=0 ∧
    q26=[17,5,1,3,0,a] ∧ q27=[14,13,6,4,3,a] ∧
    q28=[9,7,13,8,6,2*a+c] ∧ q29=[17,11,12,14,6+2*a+c] ∧
    (q28.getD 5 0+d)/10=0) ∨
  (x=9 ∧ a=0 ∧ c=0 ∧
    q26=[17,5,1,3,0,18] ∧ q27=[14,13,6,4,3,9] ∧
    q28=[9,7,13,8,6,18] ∧ q29=[17,11,12,14,15] ∧
    (q28.getD 5 0+d)/10=1) ∨
  (x=9 ∧ a=0 ∧ c=1 ∧
    q26=[17,5,1,3,0,18] ∧ q27=[14,13,6,4,3,9] ∧
    q28=[9,7,13,8,7,9] ∧ q29=[17,11,12,15,16+d] ∧
    (q28.getD 5 0+d)/10=d) ∨
  (x=9 ∧ a=1 ∧
    q26=[17,5,1,3,1,9] ∧ q27=[14,13,6,4,4,10+b] ∧
    q28=[9,7,13,8,9,2*b+c] ∧ q29=[17,11,12,17,9+2*b+c] ∧
    (q28.getD 5 0+d)/10=0)

private theorem zero_cells : ∀ a b c d : Fin 2,
    six26 0 a=[17,5,1,3,0,a.val] ∧
    six27 0 a b=[14,13,6,4,3,a.val] ∧
    six28 0 a b c=[9,7,13,8,6,2*a.val+c.val] ∧
    five29 0 a b c d=[17,11,12,14,6+2*a.val+c.val] ∧
    ((six28 0 a b c).getD 5 0+d.val)/10=0 := by
  decide +kernel

private theorem nine_zero_zero_cells : ∀ b d : Fin 2,
    six26 9 0=[17,5,1,3,0,18] ∧
    six27 9 0 b=[14,13,6,4,3,9] ∧
    six28 9 0 b 0=[9,7,13,8,6,18] ∧
    five29 9 0 b 0 d=[17,11,12,14,15] ∧
    ((six28 9 0 b 0).getD 5 0+d.val)/10=1 := by
  decide +kernel

private theorem nine_zero_one_cells : ∀ b d : Fin 2,
    six26 9 0=[17,5,1,3,0,18] ∧
    six27 9 0 b=[14,13,6,4,3,9] ∧
    six28 9 0 b 1=[9,7,13,8,7,9] ∧
    five29 9 0 b 1 d=[17,11,12,15,16+d.val] ∧
    ((six28 9 0 b 1).getD 5 0+d.val)/10=d.val := by
  decide +kernel

private theorem nine_one_cells : ∀ b c d : Fin 2,
    six26 9 1=[17,5,1,3,1,9] ∧
    six27 9 1 b=[14,13,6,4,4,10+b.val] ∧
    six28 9 1 b c=[9,7,13,8,9,2*b.val+c.val] ∧
    five29 9 1 b c d=[17,11,12,17,9+2*b.val+c.val] ∧
    ((six28 9 1 b c).getD 5 0+d.val)/10=0 := by
  decide +kernel

private theorem two_values (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  have values : a.val=0 ∨ a.val=1 := by omega
  rcases values with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

theorem rows_certificate (x : Nat) (a b c d : Fin 2) (hx : x=0 ∨ x=9) :
    Rows x a.val b.val c.val d.val
      (six26 x a) (six27 x a b) (six28 x a b c) (five29 x a b c d) := by
  rcases hx with rfl | rfl
  · obtain ⟨q26,q27,q28,q29,last⟩ := zero_cells a b c d
    exact Or.inl ⟨rfl,q26,q27,q28,q29,last⟩
  · rcases two_values a with rfl | rfl
    · rcases two_values c with rfl | rfl
      · obtain ⟨q26,q27,q28,q29,last⟩ := nine_zero_zero_cells b d
        exact Or.inr (Or.inl ⟨rfl,rfl,rfl,q26,q27,q28,q29,last⟩)
      · obtain ⟨q26,q27,q28,q29,last⟩ := nine_zero_one_cells b d
        exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,q26,q27,q28,q29,last⟩))
    · obtain ⟨q26,q27,q28,q29,last⟩ := nine_one_cells b c d
      exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,q26,q27,q28,q29,last⟩))

theorem fourth_values (x a b c d : Nat) (q26 q27 q28 q29 : List Nat)
    (h : Rows x a b c d q26 q27 q28 q29) :
    q29.getD 3 0=14 ∨ q29.getD 3 0=15 ∨ q29.getD 3 0=17 := by
  rcases h with
    ⟨_,_,_,_,last,_⟩ |
    ⟨_,_,_,_,_,_,last,_⟩ |
    ⟨_,_,_,_,_,_,last,_⟩ |
    ⟨_,_,_,_,_,last,_⟩
  · rw [last]; exact Or.inl rfl
  · rw [last]; decide
  · rw [last]; exact Or.inr (Or.inl rfl)
  · rw [last]; exact Or.inr (Or.inr rfl)

theorem zero_return (x a b c d : Nat) (q26 q27 q28 q29 : List Nat)
    (h : Rows x a b c d q26 q27 q28 q29) (hx : x=0) :
    q29=[17,11,12,14,6+2*a+c] ∧ (q28.getD 5 0+d)/10=0 := by
  rcases h with
    ⟨_,_,_,_,last,carry⟩ |
    ⟨nine,_,_,_,_,_,_,_⟩ |
    ⟨nine,_,_,_,_,_,_,_⟩ |
    ⟨nine,_,_,_,_,_,_⟩
  · exact ⟨last,carry⟩
  · exact False.elim ((by decide : (0:Nat)≠9) (hx.symm.trans nine))
  · exact False.elim ((by decide : (0:Nat)≠9) (hx.symm.trans nine))
  · exact False.elim ((by decide : (0:Nat)≠9) (hx.symm.trans nine))

#print axioms rows_certificate
#print axioms fourth_values
#print axioms zero_return
end W20ScalarT240.Terminal25ZeroSixth
