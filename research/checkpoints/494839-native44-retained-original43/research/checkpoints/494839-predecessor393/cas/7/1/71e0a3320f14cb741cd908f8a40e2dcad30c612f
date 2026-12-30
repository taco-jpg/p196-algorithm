import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61FourteenEightSixtyFive
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row65wide (c : Fin 2) (u : Fin 19) (d : Fin 2) : List Nat :=
  (step 64 [15,9,3,14,13+c.val,u.val] d.val).take 5

theorem fifth_image (c : Fin 2) (u : Fin 19) (d : Fin 2) :
    (row65wide c u d).getD 4 0=
      (u.val+1)%10+3+c.val+(u.val+d.val)/10 := by
  change (u.val+(13+c.val+1)/10)%10+
      (13+c.val+(u.val+d.val)/10)%10=
    (u.val+1)%10+3+c.val+(u.val+d.val)/10
  have hc : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have hd : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have low : (13+c.val+1)/10=1 := by omega
  have carry : (u.val+d.val)/10≤1 := by omega
  rw [low]
  omega

theorem fifth_upper (c : Fin 2) (u : Fin 19) (d : Fin 2) :
    (row65wide c u d).getD 4 0≤14 := by
  rw [fifth_image]
  have hc : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have hd : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have carry : (u.val+d.val)/10≤1 := by omega
  have digit := Nat.mod_lt (u.val+1) (by decide : 0<10)
  omega

def SixthPorts (u d : Nat) : Prop :=
  (1≤u ∧ u≤4 ∧ (u+d)/10=0) ∨
  (u=9 ∧ d=0) ∨
  (10≤u ∧ u≤13 ∧ (u+d)/10=1)

theorem sixth_ports (u d : Nat) (hu : u≤18) (hd : d≤1)
    (upper : (u+1)%10+4+(u+d)/10≤9)
    (not_five : (u+1)%10+4+(u+d)/10≠5) : SixthPorts u d := by
  unfold SixthPorts
  by_cases low : u≤8
  · have quotient : (u+d)/10=0 := by omega
    have digit : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    rw [digit,quotient] at upper not_five
    exact Or.inl ⟨by omega,by omega,quotient⟩
  · by_cases nine : u=9
    · subst u
      have dzero : d=0 := by omega
      exact Or.inr (Or.inl ⟨rfl,dzero⟩)
    · have lower : 10≤u := by omega
      have quotient : (u+d)/10=1 := by omega
      have digit : (u+1)%10=u-9 := by omega
      rw [digit,quotient] at upper
      exact Or.inr (Or.inr ⟨lower,by omega,quotient⟩)

#print axioms fifth_image
#print axioms fifth_upper
#print axioms sixth_ports
end W20ScalarT240.Terminal61FourteenEightSixtyFive
