import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13SevenTenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source8 (k j i : Fin 2) (p q r : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,q,r]

def image7 (k j i : Fin 2) (p q r d : Nat) : List Nat :=
  (step 12 (source8 k j i p q r) d).take 7

private theorem bit_cases : ∀ i : Fin 2, i=0 ∨ i=1 := by
  decide +kernel

theorem image7_value (k j i : Fin 2) (p q r d : Nat) :
    (image7 k j i p q r d).getD 6 0=
      (r+(q+(p+i.val)/10)/10)%10+(q+(r+d)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem sixth10_seventh_source (p q i b c : Nat)
    (ib : i≤1) (qb : q≤18) (bb : b≤1) (cb : c≤1)
    (pp : p=4 ∨ p=13)
    (cut6 : b=(q+c)/10)
    (value : (q+(p+i)/10)%10+(p+b)%10=10) :
    q=6+9*b := by
  have bs : b=0 ∨ b=1 := by omega
  rcases pp with rfl | rfl
  · have low : (4+i)/10=0 := by omega
    rw [low] at value
    rcases bs with rfl | rfl
    · change q%10+4=10 at value
      omega
    · change q%10+5=10 at value
      omega
  · have low : (13+i)/10=1 := by omega
    rw [low] at value
    rcases bs with rfl | rfl
    · change (q+1)%10+3=10 at value
      omega
    · change (q+1)%10+4=10 at value
      omega

theorem reflected_bounds (q b c : Nat)
    (bb : b≤1) (cb : c≤1) (qcase : q=6+9*b) :
    5≤(q+c)%10 ∧ (q+c)%10≤7 := by
  have bs : b=0 ∨ b=1 := by omega
  rcases bs with rfl | rfl
  · have q6 : q=6 := by omega
    subst q
    omega
  · have q15 : q=15 := by omega
    subst q
    omega

theorem image7_bounds (k j i : Fin 2) (p q r d b c : Nat)
    (bb : b≤1) (cb : c≤1) (qcase : q=6+9*b)
    (cut7 : c=(r+d)/10) :
    5≤(image7 k j i p q r d).getD 6 0 ∧
      (image7 k j i p q r d).getD 6 0≤16 := by
  rw [image7_value,←cut7]
  have reflected := reflected_bounds q b c bb cb qcase
  have small : (r+(q+(p+i.val)/10)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  omega

#print axioms image7_value
#print axioms sixth10_seventh_source
#print axioms reflected_bounds
#print axioms image7_bounds
end W20ScalarT240.Terminal13SevenTenIncoming
