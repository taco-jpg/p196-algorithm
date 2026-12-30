import Std
import Lean.Elab.Tactic.Omega

/-! Closed scalar implication used by the SAME source1 positive-tail
exclusion. All source and image carry variables remain independent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics.B581U9SourceOnePositiveTailScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem four_map_positive_tail_first_cells
    (p a v k l gP gA gV gK sP sA sV sK sL uP uA uV uK : Nat)
    (ha : a≤12)
    (hsP : sP≤1) (hsA : sA≤1) (hsV : sV≤1)
    (hsK : sK≤1) (hsL : sL≤1)
    (huP : uP≤1) (huA : uA≤1) (huV : uV≤1) (huK : uK≤1)
    (hrP : (p+sP)/10=0)
    (hrA : (a+sA)/10=1)
    (hrV : (v+sV)/10=1)
    (hrK : (k+sK)/10=1)
    (hrL : (l+sL)/10=1)
    (hgP : gP=p%10+(p+sP)%10)
    (hgA : gA=a%10+(a+sA)%10)
    (hgV : gV=(v+1)%10+(v+sV)%10)
    (hgK : gK=(k+1)%10+(k+sK)%10)
    (hPA : gP%10+(2+(gP+uP)/10)=a)
    (hAV : (gA+1)%10+(7+(gA+uA)/10)=v)
    (hVK : gV%10+(8+(gV+uV)/10)=k)
    (hKL : gK%10+(gK+uK)/10=l) :
    p=4 ∧ sP=1 ∧ uP=1 ∧ a=12 ∧ sA=0 ∧
      v=12 ∧ sV=1 ∧ k=14 ∧ sK=0 := by
  have hACases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by omega
  rcases hACases with rfl | rfl | rfl | rfl <;> omega

#print axioms four_map_positive_tail_first_cells
end UniformCapLeftTailDynamics.B581U9SourceOnePositiveTailScalar
