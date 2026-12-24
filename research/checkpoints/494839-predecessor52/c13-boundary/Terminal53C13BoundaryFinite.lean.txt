import P196.W20ScalarT240.ExceptionalPrefix

/-!
Fifth-coordinate obstruction for one original moving48 prefix.
The sixth source coefficient supplies the low digit, and the SAME deeper
inlet supplies the high digit through (w+c)/10. No new domain is enumerated.
The moving-output projection is credited to FourteenBackFinite9fa7ff96.
SOURCE ONLY: compilation, replay, and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53C13Boundary
open ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

/-- The actual sixth low digit is nonnegative. The target fifth therefore
dominates the source fifth's high digit, with the SAME depth-six inlet. -/
theorem moving_target_fifth_ge_high (v a z x y w c : Nat) (dst : List Nat)
    (he : partialEdgeB 48 [v,a,z,x,y,w] dst c=true) :
    (y+(w+c)/10)%10≤dst.getD 4 0 := by
  have hout := moving_output 48 [v,a,z,x,y,w] dst c (by decide) he
  have hcoord : dst.getD 4 0 =
      (norm [v,a,z,x,y,w] (leftLow 48 (cut 48))).1.getD 5 0 +
        (y+(w+c)/10)%10 := by
    rw [←hout]
    rfl
  omega

/-- Source fifth6/15 forces target fifth at least5. The high inlet to that
source cell is exactly (w+c)/10; the low summand uses the actual sixth cell. -/
theorem target_fifth_lower (a z x y w c : Nat) (dst : List Nat)
    (hy : y=6 ∨ y=15) (hc5 : (w+c)/10≤1)
    (he : partialEdgeB 48 [7,a,z,x,y,w] dst c=true) :
    5≤dst.getD 4 0 := by
  have hcoord := moving_target_fifth_ge_high 7 a z x y w c dst he
  have hhigh : 5≤(y+(w+c)/10)%10 := by
    rcases hy with rfl | rfl <;> omega
  omega

#print axioms moving_target_fifth_ge_high
#print axioms target_fifth_lower
end W20ScalarT240.Terminal53C13Boundary
