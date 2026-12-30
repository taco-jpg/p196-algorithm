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
  have hACases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by
    clear hrP hrV hrK hrL hgP hgA hgV hgK hPA hAV hVK hKL
    omega
  have hsACases : sA=0 ∨ sA=1 := by
    clear hrP hrA hrV hrK hrL hgP hgA hgV hgK hPA hAV hVK hKL
    omega
  have hsVCases : sV=0 ∨ sV=1 := by
    clear hrP hrA hrV hrK hrL hgP hgA hgV hgK hPA hAV hVK hKL
    omega
  have hsKCases : sK=0 ∨ sK=1 := by
    clear hrP hrA hrV hrK hrL hgP hgA hgV hgK hPA hAV hVK hKL
    omega
  have huVCases : uV=0 ∨ uV=1 := by
    clear hrP hrA hrV hrK hrL hgP hgA hgV hgK hPA hAV hVK hKL
    omega
  have huKCases : uK=0 ∨ uK=1 := by
    clear hrP hrA hrV hrK hrL hgP hgA hgV hgK hPA hAV hVK hKL
    omega
  have hVCases : v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 := by
    clear hrP hrK hrL hgP hgV hgK hPA hVK hKL
    rcases hACases with rfl | rfl | rfl | rfl <;>
      rcases hsACases with rfl | rfl <;>
      subst gA <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] at * <;>
      omega
  have hNext : v=12 ∧ sV=1 ∧ k=14 ∧ sK=0 := by
    clear ha hrP hrA hgP hgA hPA hAV hACases hsACases
    rcases hVCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hsVCases with rfl | rfl <;>
      rcases huVCases with rfl | rfl <;>
      rcases hsKCases with rfl | rfl <;>
      rcases huKCases with rfl | rfl <;>
      subst gV <;>
      subst k <;>
      subst gK <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] at * <;>
      first | decide | omega | (trace_state; omega)
  have hA : a=12 ∧ sA=0 := by
    clear hrP hrK hrL hgP hgV hgK hPA hVK hKL hVCases
    rcases hACases with rfl | rfl | rfl | rfl <;>
      rcases hsACases with rfl | rfl <;>
      subst gA <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] at * <;>
      first | decide | omega | (trace_state; omega)
  have hFirst : p=4 ∧ sP=1 ∧ uP=1 := by
    clear hrA hrV hrK hrL hgA hgV hgK hAV hVK hKL
      hACases hVCases hNext hsACases hsVCases hsKCases huVCases huKCases
    have hpCases :
        p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨
        p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by
      clear hgP hPA
      omega
    have hsPCases : sP=0 ∨ sP=1 := by
      clear hgP hPA
      omega
    have huPCases : uP=0 ∨ uP=1 := by
      clear hgP hPA
      omega
    rcases hpCases with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      rcases hsPCases with rfl | rfl <;>
      rcases huPCases with rfl | rfl <;>
      subst gP <;>
      simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] at * <;>
      first | decide | omega | (trace_state; omega)
  exact ⟨hFirst.1, hFirst.2.1, hFirst.2.2,
    hA.1, hA.2, hNext.1, hNext.2.1, hNext.2.2.1, hNext.2.2.2⟩

#print axioms four_map_positive_tail_first_cells
end UniformCapLeftTailDynamics.B581U9SourceOnePositiveTailScalar
