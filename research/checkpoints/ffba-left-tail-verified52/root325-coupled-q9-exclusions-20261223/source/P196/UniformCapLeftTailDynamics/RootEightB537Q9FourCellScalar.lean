import Std
import Lean.Elab.Tactic.Omega

/-! Scalar rigidity for the original B537 Q11 prefixes [9,11,10,4]
and [9,11,10,8], using the actual Q9 terminal-state bounds.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9FourCellScalar

theorem second_low_head
    (x s k : Nat) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+1+s=8+9*k) :
    (x=3 ∧ s=1 ∧ k=0) ∨ (x=8 ∧ s=0 ∧ k=1) := by
  omega

theorem second_high_head
    (x s k : Nat) (hx : x≤17) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+1+s=8+9*k+20) :
    x=13 ∧ s=1 ∧ k=0 := by
  omega

theorem zero_positive_normal_impossible
    (x s d k : Nat) (hx : x≤10) (hs : s≤1) (hd : 2≤d)
    (hCell : 2*x+s=d+9*k+20) : False := by
  omega

theorem third_low_head
    (x s k : Nat) (hLower : 5≤x+1) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+s=2+9*k) :
    x=5 ∧ s=1 ∧ k=1 := by
  omega

theorem third_high_head
    (x s k : Nat) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+1+s=2+9*k+20) :
    (x=10 ∧ s=1 ∧ k=0) ∨ (x=15 ∧ s=0 ∧ k=1) := by
  omega

theorem large_terminal_zero_source_impossible
    (x s d k : Nat)
    (hLower : 9≤x+1) (hs : s≤1) (hk : k≤1) (hd : d≤6)
    (hCell : 2*x+1+s=d+9*k) : False := by
  omega

theorem fourth_high_head
    (x s d k : Nat) (hx : x≤14) (hs : s≤1) (hk : k≤1)
    (hd : d=2 ∨ d=6)
    (hCell : 2*x+1+s=d+9*k+20) :
    (d=2 ∧ x=10 ∧ s=1 ∧ k=0) ∨
      (d=6 ∧ x=12 ∧ s=1 ∧ k=0) := by
  omega

#print axioms second_low_head
#print axioms second_high_head
#print axioms zero_positive_normal_impossible
#print axioms third_low_head
#print axioms third_high_head
#print axioms large_terminal_zero_source_impossible
#print axioms fourth_high_head
end B537Q9FourCellScalar
end UniformCapLeftTailDynamics
