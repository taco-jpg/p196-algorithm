import SeventeenColumn24Scalar

namespace P196.Research.EighteenOneSeventeenForcedNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem zero_one_zero_three_high_forces_large
    (u v w a b c : Nat) (huUpper : u ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hUHigh : 1 = (u + a) / 10)
    (hT : v = u % 10 + (u + a) % 10)
    (hTHigh : 1 = (v + b) / 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hRHigh : 1 = (w + c) / 10) :
    17 ≤ u := by
  by_cases hLarge : 17 ≤ u
  · exact hLarge
  · have hU : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 := by
      clear hT hTHigh hR hRHigh hb hc
      omega
    have hA : a = 0 ∨ a = 1 := by
      clear huUpper hb hc hUHigh hT hTHigh hR hRHigh hLarge hU
      omega
    have hB : b = 0 ∨ b = 1 := by
      clear huUpper ha hc hUHigh hT hTHigh hR hRHigh hLarge hU hA
      omega
    rcases hU with hU | hU | hU | hU | hU | hU | hU | hU <;>
      rcases hA with hA | hA <;> rcases hB with hB | hB <;>
      subst u a b <;> subst v w <;> omega

theorem same_one_seventeen_two_forces_nine
    (z e f p k n u v w a b c : Nat)
    (he : e ≤ 1) (hf : f ≤ 1) (hk : k ≤ 1) (hn : n ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hP : p = (z + e) % 10 + (2 + 9 * e + f) % 10)
    (hHigh : k = (p + n) / 10)
    (hEmit : u = p % 10 + 8 + k)
    (hUHigh : 1 = (u + a) / 10)
    (hT : v = u % 10 + (u + a) % 10)
    (hTHigh : 1 = (v + b) / 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hRHigh : 1 = (w + c) / 10) :
    p = 9 ∧ k = n ∧ u = 17 + k ∧ (u = 17 ∨ u = 18) := by
  have hBounds := P196.Research.SeventeenColumn24.same_ancestor24_bounds
    5 z e f p (by decide) (by decide) he hf hP
  have hResidue : p % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hU18 : u ≤ 18 := by
    clear he hf hn ha hb hc hP hHigh hUHigh hT hTHigh hR hRHigh hBounds
    omega
  have hLarge := zero_one_zero_three_high_forces_large u v w a b c
    hU18 ha hb hc hUHigh hT hTHigh hR hRHigh
  have hp9 : p = 9 := by
    clear he hf ha hb hc hP hUHigh hT hTHigh hR hRHigh
    have hp12 : p ≤ 12 := hBounds.2
    by_cases hSmall : p ≤ 8
    · have hMod : p % 10 = p := Nat.mod_eq_of_lt (by omega)
      have hDiv : (p + n) / 10 = 0 := Nat.div_eq_of_lt (by omega)
      have hk0 : k = 0 := hHigh.trans hDiv
      rw [hMod, hk0] at hEmit
      omega
    · have hCases : p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
      rcases hCases with h | h | h | h <;> subst p <;> omega
  have hkn : k = n := by
    rw [hp9] at hHigh
    clear he hf hk ha hb hc hP hUHigh hT hTHigh hR hRHigh
      hEmit hBounds hResidue hU18 hLarge
    omega
  have hUForm : u = 17 + k := by
    simpa only [hp9] using hEmit
  refine ⟨hp9, hkn, hUForm, ?_⟩
  clear he hf hn ha hb hc hP hHigh hUHigh hT hTHigh hR hRHigh
    hEmit hBounds hResidue hU18 hLarge hp9 hkn
  omega

#print axioms same_one_seventeen_two_forces_nine
end P196.Research.EighteenOneSeventeenForcedNine
