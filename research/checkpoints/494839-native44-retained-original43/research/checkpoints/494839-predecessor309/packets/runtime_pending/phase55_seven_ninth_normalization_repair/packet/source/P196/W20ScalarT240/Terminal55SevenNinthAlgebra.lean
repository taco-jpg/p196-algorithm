import P196.W20ScalarT240.Terminal55SevenEighthAlgebra

namespace W20ScalarT240.Terminal55SevenNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ninth56 (z r x n theta : Nat) : Nat :=
  (n+(x+Terminal55SevenNine.low55 z r)/10)%10+(n+theta)%10

def eighth57 (u s t q iota : Nat) : Nat :=
  (q+(t+(s+u/10)/10)/10)%10+(t+(q+iota)/10)%10

/-- Source55 uses the low exit of its identical eight-cell prefix. -/
theorem source_ninth (m y z r x n theta : Nat)
    (hm : m=9 ∨ m=14) (hy : y=11 ∨ y=13) :
    ((step 55 [7,6,7,m,y,z,r,x,n] theta).take 9).getD 8 0=
      ninth56 z r x n theta := by
  rcases hm with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

/-- Moving56 crops nine source cells to eight target cells. -/
theorem moving_ninth (v u s t q iota : Nat) (hv : v=3 ∨ v=7) :
    ((step 56 [14,12,15,9,v,u,s,t,q] iota).take 8).getD 7 0=
      eighth57 u s t q iota := by
  rcases hv with rfl | rfl <;> rfl

theorem ninth56_bound (z r x n theta : Nat) : ninth56 z r x n theta≤18 := by
  have h1 := Nat.mod_lt (n+(x+Terminal55SevenNine.low55 z r)/10) (by decide : 0<10)
  have h2 := Nat.mod_lt (n+theta) (by decide : 0<10)
  unfold ninth56
  omega

theorem eighth57_bound (u s t q iota : Nat) : eighth57 u s t q iota≤18 := by
  have h1 := Nat.mod_lt (q+(t+(s+u/10)/10)/10) (by decide : 0<10)
  have h2 := Nat.mod_lt (t+(q+iota)/10) (by decide : 0<10)
  unfold eighth57
  omega

/-- A second source56 nine propagates the earlier equal port through the
two new actual inlets; neither new inlet is identified in advance. -/
theorem equal_ninth_nine (u t j beta zeta iota kappa : Nat)
    (hu : u≤18) (hi : iota≤1) (hk : kappa≤1)
    (corner : (beta=0 ∧ u≤9 ∧ t=0 ∧ zeta=0) ∨
      (beta=1 ∧ 10≤u ∧ t=18 ∧ zeta=1))
    (value : j=eighth57 u 9 t 9 iota)
    (link : (j+kappa)/10=zeta) : iota=beta ∧ kappa=beta := by
  rcases corner with ⟨rfl,small,rfl,rfl⟩ | ⟨rfl,large,rfl,rfl⟩
  · have qu : u/10=0 := by omega
    unfold eighth57 at value
    rw [qu] at value
    have closed : (9+(0+(9+0)/10)/10)%10=9 := rfl
    rw [closed,Nat.zero_add] at value
    omega
  · have qu : u/10=1 := by omega
    unfold eighth57 at value
    rw [qu] at value
    have closed : (9+(18+(9+1)/10)/10)%10=0 := rfl
    rw [closed,Nat.zero_add] at value
    omega

#print axioms source_ninth
#print axioms moving_ninth
#print axioms ninth56_bound
#print axioms eighth57_bound
#print axioms equal_ninth_nine
end W20ScalarT240.Terminal55SevenNinth
