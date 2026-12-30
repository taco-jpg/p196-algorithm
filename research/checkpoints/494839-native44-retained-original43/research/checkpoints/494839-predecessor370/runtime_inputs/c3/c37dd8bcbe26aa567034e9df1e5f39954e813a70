import P196.W20ScalarT240.Terminal55SevenNineAlgebra

namespace W20ScalarT240.Terminal55SevenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def eighth56 (z r x delta : Nat) : Nat :=
  (x+Terminal55SevenNine.low55 z r)%10+(x+delta)%10

def seventh57 (u s t epsilon : Nat) : Nat :=
  (t+(s+u/10)/10)%10+(s+(t+epsilon)/10)%10

/-- The new last source digit uses the low exit of the same seven-cell row. -/
theorem source_eighth (m y z r x delta : Nat)
    (hm : m=9 ∨ m=14) (hy : y=11 ∨ y=13) :
    ((step 55 [7,6,7,m,y,z,r,x] delta).take 8).getD 7 0=
      eighth56 z r x delta := by
  rcases hm with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

/-- Moving56 crops eight source cells to seven target cells. -/
theorem moving_eighth (v u s t epsilon : Nat) (hv : v=3 ∨ v=7) :
    ((step 56 [14,12,15,9,v,u,s,t] epsilon).take 7).getD 6 0=
      seventh57 u s t epsilon := by
  rcases hv with rfl | rfl <;> rfl

theorem eighth56_bound (z r x delta : Nat) : eighth56 z r x delta≤18 := by
  have h1 := Nat.mod_lt (x+Terminal55SevenNine.low55 z r) (by decide : 0<10)
  have h2 := Nat.mod_lt (x+delta) (by decide : 0<10)
  unfold eighth56
  omega

theorem seventh57_bound (u s t epsilon : Nat) : seventh57 u s t epsilon≤18 := by
  have h1 := Nat.mod_lt (t+(s+u/10)/10) (by decide : 0<10)
  have h2 := Nat.mod_lt (s+(t+epsilon)/10) (by decide : 0<10)
  unfold seventh57
  omega

theorem nine_equal_zero (u t l epsilon zeta : Nat)
    (hu : u≤9) (ht : t≤18) (he : epsilon≤1) (hz : zeta≤1)
    (link56 : (t+epsilon)/10=0)
    (value : l=seventh57 u 9 t epsilon)
    (link57 : (l+zeta)/10=0) : t=0 ∧ l=9 ∧ zeta=0 := by
  have qu : u/10=0 := by omega
  unfold seventh57 at value
  rw [qu,link56] at value
  change l=t%10+9 at value
  have small : t<10 := by omega
  rw [Nat.mod_eq_of_lt small] at value
  omega

theorem nine_equal_one (u t l epsilon zeta : Nat)
    (hu : 10≤u) (hu18 : u≤18) (ht : t≤18) (he : epsilon≤1) (hz : zeta≤1)
    (link56 : (t+epsilon)/10=1)
    (value : l=seventh57 u 9 t epsilon)
    (link57 : (l+zeta)/10=1) : t=18 ∧ l=9 ∧ zeta=1 := by
  have qu : u/10=1 := by omega
  unfold seventh57 at value
  rw [qu,link56] at value
  change l=(t+1)%10 at value
  omega

#print axioms source_eighth
#print axioms moving_eighth
#print axioms eighth56_bound
#print axioms seventh57_bound
#print axioms nine_equal_zero
#print axioms nine_equal_one
end W20ScalarT240.Terminal55SevenEighth
