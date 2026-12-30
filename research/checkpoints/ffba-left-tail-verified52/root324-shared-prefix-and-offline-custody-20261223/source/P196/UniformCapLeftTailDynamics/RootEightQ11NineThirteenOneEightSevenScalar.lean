import Std
import Lean.Elab.Tactic.Omega

/-! Scalar consequences of the complete Q9/Q11 five-cell obstruction.
These lemmas retain the source carry in every equation. They do not
evaluate an inverse graph or assert any trajectory membership.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q11NineThirteenOneEightSevenScalar

theorem first_normal_head
    (x s k : Nat) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+1+s=3+9*k+20) :
    (x=11 ∧ s=0 ∧ k=0) ∨ (x=15 ∧ s=1 ∧ k=1) := by
  omega

theorem excess_thirteen_image
    (g u : Nat) (hg : g≤18) (hu : u≤1)
    (hHead : g%10+(3+(g+u)/10)=13) :
    g=9 ∧ u=1 := by
  omega

theorem excess_thirteen_source
    (x s : Nat) (hx : x≤18) (hs : s≤1)
    (hReverse : (x+s)/10=0)
    (hImage : (x+1)%10+(x+s)%10=9) :
    (x=4 ∧ s=0) ∨ (x=9 ∧ s=0) := by
  have hSmall : x+s<10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hImage
  by_cases hNine : x=9
  · exact Or.inr ⟨hNine,by omega⟩
  · have hLeft : x+1<10 := by omega
    rw [Nat.mod_eq_of_lt hLeft] at hImage
    exact Or.inl ⟨by omega,by omega⟩

theorem next_one_image
    (g u : Nat) (hg : g≤18) (hu : u≤1)
    (hReverse : (g+u)/10=1) (hHead : g%10=1) :
    g=11 := by
  omega

theorem next_one_source
    (x a s : Nat) (hx : x≤18) (ha : a≤1) (hs : s≤1)
    (hReverse : (x+s)/10=0)
    (hImage : (x+a)%10+(x+s)%10=11) :
    x=5 ∧ a+s=1 := by
  have hSmall : x+s<10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hImage
  have hLeft : x+a<10 := by omega
  rw [Nat.mod_eq_of_lt hLeft] at hImage
  constructor <;> omega

theorem fourth_normal_head
    (x s k : Nat) (hx : x≤14) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+s=6+9*k+20) :
    x=13 ∧ s=0 ∧ k=0 := by
  omega

theorem last_normal_head_impossible
    (x s k : Nat) (hLower : 9≤x+1) (hs : s≤1) (hk : k≤1)
    (hCell : 2*x+1+s=1+9*k) : False := by
  omega

#print axioms first_normal_head
#print axioms excess_thirteen_image
#print axioms excess_thirteen_source
#print axioms next_one_image
#print axioms next_one_source
#print axioms fourth_normal_head
#print axioms last_normal_head_impossible
end Q11NineThirteenOneEightSevenScalar
end UniformCapLeftTailDynamics

