import P196.W20ScalarT240.Terminal55SevenSixthAlgebra

namespace W20ScalarT240.Terminal55SevenSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seventh56 (z r a : Nat) : Nat :=
  (r+(z+1)/10)%10+(r+a)%10

def sixth57 (u s b : Nat) : Nat :=
  (s+u/10)%10+(u+(s+b)/10)%10

/-- Only the new last column is expanded; the accepted six-prefix is reused. -/
theorem source_seventh (m y z r a : Nat)
    (hm : m=9 ∨ m=14) (hy : y=11 ∨ y=13) :
    ((step 55 [7,6,7,m,y,z,r] a).take 7).getD 6 0=seventh56 z r a := by
  rcases hm with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

/-- Moving56 crops seven source cells to six output cells. Its delayed
high digit uses the SAME source56 cut6=(s+b)/10. -/
theorem moving_seventh (v u s b : Nat) (hv : v=3 ∨ v=7) :
    ((step 56 [14,12,15,9,v,u,s] b).take 6).getD 5 0=sixth57 u s b := by
  rcases hv with rfl | rfl <;> rfl

theorem seventh56_bound (z r a : Nat) : seventh56 z r a≤18 := by
  have h1 := Nat.mod_lt (r+(z+1)/10) (by decide : 0<10)
  have h2 := Nat.mod_lt (r+a) (by decide : 0<10)
  unfold seventh56
  omega

theorem sixth57_bound (u s b : Nat) : sixth57 u s b≤18 := by
  have h1 := Nat.mod_lt (s+u/10) (by decide : 0<10)
  have h2 := Nat.mod_lt (u+(s+b)/10) (by decide : 0<10)
  unfold sixth57
  omega

#print axioms source_seventh
#print axioms moving_seventh
#print axioms seventh56_bound
#print axioms sixth57_bound
end W20ScalarT240.Terminal55SevenSeventh
