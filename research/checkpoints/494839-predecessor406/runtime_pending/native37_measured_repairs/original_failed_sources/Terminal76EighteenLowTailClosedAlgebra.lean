import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal76EighteenLowTailClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem coordinate76 (w d : Nat) :
    ((step 76 [1,2,13,18,w] d).take 4).getD 3 0=
      (w+1)%10+(18+(w+d)/10)%10 := by rfl

theorem fourth77_lower (w d : Nat) (hw : w≤18) (hd : d≤1) :
    8≤(w+1)%10+(18+(w+d)/10)%10 := by
  have quotient : (w+d)/10≤1 := by omega
  have cutCases : (w+d)/10=0 ∨ (w+d)/10=1 := by omega
  rcases cutCases with zero | one
  · rw [zero]
    change 8≤(w+1)%10+8
    omega
  · rw [one]
    change 8≤(w+1)%10+9
    omega

theorem row78_literal (x a : Nat) (gate : (x+a)/10=0) :
    (step 77 [3,6,13,x] a).take 4=
      [7,13,6,(x+1)%10+(x+a)%10] := by
  change [4+(3+(6+(13+(x+a)/10)/10)/10)%10,
    6+(6+(13+(x+a)/10)/10)%10,
    3+(13+(x+a)/10)%10,(x+1)%10+(x+a)%10]=
      [7,13,6,(x+1)%10+(x+a)%10]
  rw [gate]
  rfl

theorem coordinate78 (u b : Nat) :
    ((step 78 [7,13,6,u] b).take 4).getD 3 0=
      u%10+(6+(u+b)/10)%10 := by rfl

theorem low_pair_excluded (x a u b v c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (lower : 8≤x)
    (gate77 : (x+a)/10=0)
    (image78 : u=(x+1)%10+(x+a)%10)
    (image79 : v=u%10+(6+(u+b)/10)%10)
    (gate79 : (v+c)/10=0) : False := by
  have cutCases : (x=8 ∧ a=0) ∨ (x=8 ∧ a=1) ∨ (x=9 ∧ a=0) := by
    omega
  rcases cutCases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change u=17 at image78
    subst u
    have quotient : (17+b)/10=1 := by omega
    rw [quotient] at image79
    change v=14 at image79
    omega
  · change u=18 at image78
    subst u
    have quotient : (18+b)/10=1 := by omega
    rw [quotient] at image79
    change v=15 at image79
    omega
  · change u=9 at image78
    subst u
    have quotient : (9+b)/10≤1 := by omega
    have remainder : (6+(9+b)/10)%10=6+(9+b)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [remainder] at image79
    change v=9+(6+(9+b)/10) at image79
    omega

#print axioms coordinate76
#print axioms fourth77_lower
#print axioms row78_literal
#print axioms coordinate78
#print axioms low_pair_excluded
end W20ScalarT240.Terminal76EighteenLowTailClosed
