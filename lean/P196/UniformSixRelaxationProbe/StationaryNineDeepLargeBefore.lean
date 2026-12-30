import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 250000
set_option maxRecDepth 4096

namespace UniformSixRelaxationProbe.StationaryNineDeepLargeBefore

theorem large_before (a j q k s l v : Nat)
    (_jb : j≤1) (_kb : k≤1)
    (nonzero : 2≤a ∨ (a=1 ∧ j=1))
    (_small : 0=(a+j)/10)
    (_odd : q=(a+j)%10+a%10) (_carry : k=(q+0)/10 ∨ k=(q+1)/10)
    (_even : s=(17+k)%10+(q+1)%10)
    (selected : (s=9 ∧ l=1 ∧ v=9) ∨ (s=10 ∧ l=0 ∧ v=0) ∨ (s=14 ∧ l=1 ∧ v=9)) :
    (a=5 ∧ j=0 ∧ q=10 ∧ k=1 ∧ s=9 ∧ l=1 ∧ v=9) ∨
    (a=5 ∧ j=1 ∧ q=11 ∧ k=1 ∧ s=10 ∧ l=0 ∧ v=0) ∨
    (a=3 ∧ j=0 ∧ q=6 ∧ k=0 ∧ s=14 ∧ l=1 ∧ v=9) ∨
    (a=7 ∧ j=1 ∧ q=15 ∧ k=1 ∧ s=14 ∧ l=1 ∧ v=9) := by
  have small : a+j<10 := by
    clear _jb _kb nonzero _odd _carry _even selected
    omega
  have ab : a<10 := by
    clear _jb _kb nonzero _small _odd _carry _even selected
    omega
  have oddEq : q=2*a+j := by
    rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt ab] at _odd
    clear _kb nonzero _small _carry _even selected
    omega
  have qb : 3≤q ∧ q≤18 := by
    clear _kb _odd _carry _even selected
    omega
  have highRem : (17+k)%10=7+k := by
    clear _jb nonzero _small _odd _carry _even selected small ab oddEq qb
    omega
  rw [highRem] at _even
  clear _small _odd small ab highRem nonzero
  have bit : k=0 ∨ k=1 := by
    clear _jb oddEq qb _carry _even selected
    omega
  rcases bit with rfl | rfl
  · have upper : q≤9 := by
      clear _even selected
      omega
    by_cases atNine : q=9
    · exfalso
      have sq : s=7 := by simpa [atNine] using _even
      clear _carry _even oddEq qb _jb _kb upper
      rcases selected with h | h | h <;> omega
    · have rem : (q+1)%10=q+1 := Nat.mod_eq_of_lt (by omega)
      rw [rem] at _even
      clear _carry
      rcases selected with h | h | h
      · exfalso
        omega
      · exfalso
        omega
      · rcases h with ⟨hs, hl, hv⟩
        have params : a=3 ∧ j=0 ∧ q=6 := by omega
        exact Or.inr (Or.inr (Or.inl
          ⟨params.1, params.2.1, params.2.2, rfl, hs, hl, hv⟩))
  · have lower : 9≤q := by
      clear _even selected
      omega
    have rem : (q+1)%10=q-9 := by
      clear _jb _kb oddEq _carry _even selected
      omega
    rw [rem] at _even
    clear _carry
    rcases selected with h | h | h
    · rcases h with ⟨hs, hl, hv⟩
      have params : a=5 ∧ j=0 ∧ q=10 := by omega
      exact Or.inl ⟨params.1, params.2.1, params.2.2, rfl, hs, hl, hv⟩
    · rcases h with ⟨hs, hl, hv⟩
      have params : a=5 ∧ j=1 ∧ q=11 := by omega
      exact Or.inr (Or.inl
        ⟨params.1, params.2.1, params.2.2, rfl, hs, hl, hv⟩)
    · rcases h with ⟨hs, hl, hv⟩
      have params : a=7 ∧ j=1 ∧ q=15 := by omega
      exact Or.inr (Or.inr (Or.inr
        ⟨params.1, params.2.1, params.2.2, rfl, hs, hl, hv⟩))

end UniformSixRelaxationProbe.StationaryNineDeepLargeBefore

#print axioms UniformSixRelaxationProbe.StationaryNineDeepLargeBefore.large_before
