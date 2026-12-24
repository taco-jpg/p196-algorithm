import P196.Prefix10171.Branch1279.PhysicalTransport

/-! SOURCE_ONLY_UNCOMPILED. One supplied physical predecessor Z -> A.
No predecessor existence, earlier row, or actual196 wrapper is asserted.
The exact accepted Foundation/Transport APIs supply every original carry
equation. V>=3 retains all reflected overlaps. Both width/clock branches
are classified. Outside all active native gates. -/

namespace P196.Prefix10176.OnePredecessorSixHeads

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem nongrowth_six_tail_cases
    (p q r s Y T : Nat)
    (_hp : p ≤ 18) (_hq : q ≤ 18)
    (_hr : r ≤ 1) (_hs : s ≤ 1)
    (_hPQuot : 0 = (p + r) / 10)
    (_hY : Y = p % 10 + (p + r) % 10)
    (_hQQuot : r = (q + s) / 10)
    (_hT : T = (q + p / 10) % 10 + (q + s) % 10)
    (_hTargets : (Y = 3 ∧ T = 9) ∨ (Y = 3 ∧ T = 14) ∨ (Y = 8 ∧ T = 9)) :
    (Y = 3 ∧ T = 9 ∧ p = 1 ∧ r = 1 ∧ (q = 9 ∨ q = 14) ∧ s = 1) ∨
      (Y = 3 ∧ T = 14 ∧ p = 1 ∧ r = 1 ∧ q = 17 ∧ s = 0) ∨
      (Y = 8 ∧ T = 9 ∧ p = 4 ∧ r = 0 ∧ q = 4 ∧ s = 1) := by
  have hpCases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by
    clear _hq _hr _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hqCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by
    clear hpCases _hp _hr _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hrCases : r = 0 ∨ r = 1 := by
    clear hpCases hqCases _hp _hq _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hsCases : s = 0 ∨ s = 1 := by
    clear hpCases hqCases hrCases _hp _hq _hr _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hHeads : (p = 1 ∧ r = 1) ∨ (p = 4 ∧ r = 0) := by
    clear hqCases hsCases _hq _hs _hQQuot _hT
    rcases hpCases with _hp0 | _hp1 | _hp2 | _hp3 | _hp4 | _hp5 | _hp6 | _hp7 | _hp8 | _hp9 | _hp10 | _hp11 | _hp12 | _hp13 | _hp14 | _hp15 | _hp16 | _hp17 | _hp18 <;>
      rcases hrCases with _hr0 | _hr1 <;>
      rcases _hTargets with ⟨_hY3, _hT9⟩ | ⟨_hY3, _hT14⟩ | ⟨_hY8, _hT9⟩ <;>
      subst p <;> subst r <;> omega
  rcases hHeads with ⟨_hp1, _hr1⟩ | ⟨_hp4, _hr0⟩
  · rcases hqCases with _hq0 | _hq1 | _hq2 | _hq3 | _hq4 | _hq5 | _hq6 | _hq7 | _hq8 | _hq9 | _hq10 | _hq11 | _hq12 | _hq13 | _hq14 | _hq15 | _hq16 | _hq17 | _hq18 <;>
      rcases hsCases with _hs0 | _hs1 <;>
      subst p <;> subst q <;> subst r <;> subst s <;> omega
  · rcases hqCases with _hq0 | _hq1 | _hq2 | _hq3 | _hq4 | _hq5 | _hq6 | _hq7 | _hq8 | _hq9 | _hq10 | _hq11 | _hq12 | _hq13 | _hq14 | _hq15 | _hq16 | _hq17 | _hq18 <;>
      rcases hsCases with _hs0 | _hs1 <;>
      subst p <;> subst q <;> subst r <;> subst s <;> omega

private theorem growth_six_tail_cases
    (p q u r s Y T : Nat)
    (_hp : p ≤ 18) (_hq : q ≤ 18)
    (_hu : u ≤ 1) (_hr : r ≤ 1) (_hs : s ≤ 1)
    (_hPQuot : u = (p + r) / 10)
    (_hY : Y = (p + 1) % 10 + (15 + u) % 10)
    (_hQQuot : r = (q + s) / 10)
    (_hT : T = (q + (p + 1) / 10) % 10 + (p + r) % 10)
    (_hTargets : (Y = 3 ∧ T = 9) ∨ (Y = 3 ∧ T = 14) ∨ (Y = 8 ∧ T = 9)) :
    Y = 8 ∧ T = 9 ∧
      ((p = 2 ∧ u = 0 ∧ (p + 1) / 10 = 0) ∨
       (p = 11 ∧ u = 1 ∧ (p + 1) / 10 = 1)) ∧
      ((q = 7 ∧ r = 0) ∨ (q = 16 ∧ r = 1)) := by
  have hpCases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by
    clear _hq _hu _hr _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hqCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by
    clear hpCases _hp _hu _hr _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have huCases : u = 0 ∨ u = 1 := by
    clear hpCases hqCases _hp _hq _hr _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hrCases : r = 0 ∨ r = 1 := by
    clear hpCases hqCases huCases _hp _hq _hu _hs _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hsCases : s = 0 ∨ s = 1 := by
    clear hpCases hqCases huCases hrCases _hp _hq _hu _hr _hPQuot _hY _hQQuot _hT _hTargets
    omega
  have hYlower : 5 ≤ Y := by
    clear hpCases hqCases hrCases hsCases _hp _hq _hr _hs _hPQuot _hQQuot _hT _hTargets
    rcases huCases with _hu0 | _hu1 <;> omega
  obtain ⟨hY8, hT9⟩ : Y = 8 ∧ T = 9 := by
    rcases _hTargets with ⟨hY3, _hT9⟩ | ⟨hY3, _hT14⟩ | ⟨hY8, hT9⟩
    · simp [hY3] at hYlower
    · simp [hY3] at hYlower
    · exact ⟨hY8, hT9⟩
  have hpChoice :
      (p = 2 ∧ u = 0 ∧ (p + 1) / 10 = 0) ∨
      (p = 11 ∧ u = 1 ∧ (p + 1) / 10 = 1) := by
    clear hqCases hsCases _hq _hs _hQQuot _hT
    rcases hpCases with _hp0 | _hp1 | _hp2 | _hp3 | _hp4 | _hp5 | _hp6 | _hp7 | _hp8 | _hp9 | _hp10 | _hp11 | _hp12 | _hp13 | _hp14 | _hp15 | _hp16 | _hp17 | _hp18 <;>
      rcases huCases with _hu0 | _hu1 <;>
      rcases hrCases with _hr0 | _hr1 <;>
      subst p <;> subst u <;> subst r <;> omega
  have hqChoice : (q = 7 ∧ r = 0) ∨ (q = 16 ∧ r = 1) := by
    rcases hpChoice with ⟨_hp2, _hu0, _hLow0⟩ | ⟨_hp11, _hu1, _hLow1⟩
    · rcases hqCases with _hq0 | _hq1 | _hq2 | _hq3 | _hq4 | _hq5 | _hq6 | _hq7 | _hq8 | _hq9 | _hq10 | _hq11 | _hq12 | _hq13 | _hq14 | _hq15 | _hq16 | _hq17 | _hq18 <;>
        rcases hrCases with _hr0 | _hr1 <;>
        rcases hsCases with _hs0 | _hs1 <;>
        subst p <;> subst q <;> subst u <;> subst r <;> subst s <;> omega
    · rcases hqCases with _hq0 | _hq1 | _hq2 | _hq3 | _hq4 | _hq5 | _hq6 | _hq7 | _hq8 | _hq9 | _hq10 | _hq11 | _hq12 | _hq13 | _hq14 | _hq15 | _hq16 | _hq17 | _hq18 <;>
        rcases hrCases with _hr0 | _hr1 <;>
        rcases hsCases with _hs0 | _hs1 <;>
        subst p <;> subst q <;> subst u <;> subst r <;> subst s <;> omega
  exact ⟨hY8, hT9, hpChoice, hqChoice⟩

theorem physical_one_predecessor_six_heads
    (Z A : Nat → Nat) (V L : Nat)
    (hV : 3 ≤ V) (haZ : Admissible V Z)
    (hZA : PhysicalStep Z A V L)
    (hHeads :
      (A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∨
      (A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∨
      (A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9)) :
    (((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∧
       L = V ∧ carry Z V = 0 ∧ Z 0 = 3 ∧ Z 1 = 1 ∧
       (Z 2 = 9 ∨ Z 2 = 14) ∧ carry Z 1 = 0 ∧ carry Z 2 = 0 ∧
       carry Z (V - 1) = 0 ∧ carry Z (V - 2) = 1 ∧ carry Z (V - 3) = 1) ∨
     ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∧
       L = V ∧ carry Z V = 0 ∧ Z 0 = 3 ∧ Z 1 = 1 ∧ Z 2 = 17 ∧
       carry Z 1 = 0 ∧ carry Z 2 = 0 ∧
       carry Z (V - 1) = 0 ∧ carry Z (V - 2) = 1 ∧ carry Z (V - 3) = 0) ∨
     ((A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9) ∧
       ((L = V ∧ carry Z V = 0 ∧ Z 0 = 3 ∧ Z 1 = 4 ∧ Z 2 = 4 ∧
          carry Z 1 = 0 ∧ carry Z 2 = 0 ∧
          carry Z (V - 1) = 0 ∧ carry Z (V - 2) = 0 ∧ carry Z (V - 3) = 1) ∨
        (L = V + 1 ∧ carry Z V = 1 ∧ Z 0 = 15 ∧ carry Z 1 = 1 ∧
          ((Z 1 = 2 ∧ carry Z 2 = 0 ∧ carry Z (V - 1) = 0) ∨
           (Z 1 = 11 ∧ carry Z 2 = 1 ∧ carry Z (V - 1) = 1)) ∧
          ((Z 2 = 7 ∧ carry Z (V - 2) = 0) ∨
           (Z 2 = 16 ∧ carry Z (V - 2) = 1)) ∧
          carry Z (V - 3) ≤ 1)))) := by
  have haA := physical_step_admissible Z A V L haZ hZA
  have hA0 : A 0 = 6 := by
    rcases hHeads with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact h0
  have hTargets : (A 1 = 3 ∧ A 2 = 9) ∨ (A 1 = 3 ∧ A 2 = 14) ∨
      (A 1 = 8 ∧ A 2 = 9) := by
    rcases hHeads with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hZ1le := haZ.2.2.1 1 (by omega)
  have hZ2le := haZ.2.2.1 2 (by omega)
  have hLow1Bound := carry_bounded Z V haZ.2.2.1 1 (by omega)
  have hHigh1Bound := carry_bounded Z V haZ.2.2.1 (V - 1) (by omega)
  have hHigh2Bound := carry_bounded Z V haZ.2.2.1 (V - 2) (by omega)
  have hHigh3Bound := carry_bounded Z V haZ.2.2.1 (V - 3) (by omega)
  have hTopBound := carry_bounded Z V haZ.2.2.1 V (Nat.le_refl V)
  have hClock : carry Z V = 0 ∨ carry Z V = 1 := by omega
  have hLow1Eq : carry Z 1 = Z 0 / 10 := rfl
  have hi2 : V - 1 - 1 = V - 2 := by omega
  have hi3 : V - 1 - 2 = V - 3 := by omega
  have ht0 : carry Z V = (Z 0 + carry Z (V - 1)) / 10 := by
    simpa using (local_facts Z V 0 haZ (by omega)).high_eq
  have ht1 : carry Z (V - 1) = (Z 1 + carry Z (V - 2)) / 10 := by
    simpa only [hi2] using (local_facts Z V 1 haZ (by omega)).high_eq
  have ht2 : carry Z (V - 2) = (Z 2 + carry Z (V - 3)) / 10 := by
    simpa only [hi3] using (local_facts Z V 2 haZ (by omega)).high_eq
  rcases hClock with hNo | hGrow
  · have hWidth : L = V := hZA.1.trans (by simp [nextWidth, hNo])
    have hq0 : 0 = (Z 0 + carry Z (V - 1)) / 10 := by
      simpa only [hNo] using ht0
    have hPairSmall : Z 0 + carry Z (V - 1) < 10 := by omega
    have hZ0Small : Z 0 < 10 := by omega
    have he0 : 6 = Z 0 % 10 + (Z 0 + carry Z (V - 1)) % 10 := by
      simpa only [hA0, carry, Nat.add_zero, Nat.sub_zero] using
        physical_nongrowth Z A V L 0 hZA haZ hNo (by omega)
    rw [Nat.mod_eq_of_lt hZ0Small, Nat.mod_eq_of_lt hPairSmall] at he0
    have hZ0 : Z 0 = 3 := by omega
    have hHigh1 : carry Z (V - 1) = 0 := by omega
    have hLow1 : carry Z 1 = 0 := by
      rw [hLow1Eq, hZ0]
    have hLow2Eq : carry Z 2 = Z 1 / 10 := by
      change (Z 1 + carry Z 1) / 10 = Z 1 / 10
      simp only [hLow1, Nat.add_zero]
    have hq1 : 0 = (Z 1 + carry Z (V - 2)) / 10 := by
      simpa only [hHigh1] using ht1
    have he1 : A 1 = Z 1 % 10 + (Z 1 + carry Z (V - 2)) % 10 := by
      simpa only [hi2, hLow1, Nat.add_zero] using
        physical_nongrowth Z A V L 1 hZA haZ hNo (by omega)
    have he2 : A 2 = (Z 2 + Z 1 / 10) % 10 +
        (Z 2 + carry Z (V - 3)) % 10 := by
      simpa only [hi3, hLow2Eq] using
        physical_nongrowth Z A V L 2 hZA haZ hNo (by omega)
    have hTail := nongrowth_six_tail_cases
      (Z 1) (Z 2) (carry Z (V - 2)) (carry Z (V - 3)) (A 1) (A 2)
      hZ1le hZ2le hHigh2Bound hHigh3Bound hq1 he1 ht2 he2 hTargets
    rcases hTail with
      ⟨hA1, hA2, hZ1, hHigh2, hZ2, hHigh3⟩ |
      ⟨hA1, hA2, hZ1, hHigh2, hZ2, hHigh3⟩ |
      ⟨hA1, hA2, hZ1, hHigh2, hZ2, hHigh3⟩
    · have hLow2 : carry Z 2 = 0 := by
        rw [hLow2Eq, hZ1]
      exact Or.inl ⟨⟨hA0, hA1, hA2⟩, hWidth, hNo, hZ0, hZ1,
        hZ2, hLow1, hLow2, hHigh1, hHigh2, hHigh3⟩
    · have hLow2 : carry Z 2 = 0 := by
        rw [hLow2Eq, hZ1]
      exact Or.inr (Or.inl ⟨⟨hA0, hA1, hA2⟩, hWidth, hNo, hZ0,
        hZ1, hZ2, hLow1, hLow2, hHigh1, hHigh2, hHigh3⟩)
    · have hLow2 : carry Z 2 = 0 := by
        rw [hLow2Eq, hZ1]
      exact Or.inr (Or.inr ⟨⟨hA0, hA1, hA2⟩,
        Or.inl ⟨hWidth, hNo, hZ0, hZ1, hZ2, hLow1, hLow2,
          hHigh1, hHigh2, hHigh3⟩⟩)
  · have hWidth : L = V + 1 := hZA.1.trans (by simp [nextWidth, hGrow])
    have hq0 : 1 = (Z 0 + carry Z (V - 1)) / 10 := by
      simpa only [hGrow] using ht0
    have hOuter := next_column_overflow_outer Z V (by omega) hGrow
    have hRep0 : A 0 = nextColumns Z V 0 := hZA.2 0 haA.1
    rw [← hRep0, hA0] at hOuter
    have hLow1Cases : carry Z 1 = 0 ∨ carry Z 1 = 1 := by omega
    have hZ0 : Z 0 = 15 := by
      rcases hLow1Cases with hc0 | hc1
      · have hz5 : Z 0 = 5 := by omega
        rw [hz5] at hq0
        omega
      · omega
    have hLow1 : carry Z 1 = 1 := by
      rw [hLow1Eq, hZ0]
    have hLow2Eq : carry Z 2 = (Z 1 + 1) / 10 := by
      change (Z 1 + carry Z 1) / 10 = (Z 1 + 1) / 10
      rw [hLow1]
    have he1 : A 1 = (Z 1 + 1) % 10 + (15 + carry Z (V - 1)) % 10 := by
      have he := physical_growth_shifted Z A V L 0 hZA haZ hGrow (by omega)
      change A 1 = (Z 1 + carry Z 1) % 10 +
        (Z 0 + carry Z (V - 1 - 0)) % 10 at he
      simpa only [hLow1, hZ0, Nat.sub_zero] using he
    have he2 : A 2 = (Z 2 + (Z 1 + 1) / 10) % 10 +
        (Z 1 + carry Z (V - 2)) % 10 := by
      have he := physical_growth_shifted Z A V L 1 hZA haZ hGrow (by omega)
      change A 2 = (Z 2 + carry Z 2) % 10 +
        (Z 1 + carry Z (V - 1 - 1)) % 10 at he
      simpa only [hLow2Eq, hi2] using he
    have hTail := growth_six_tail_cases
      (Z 1) (Z 2) (carry Z (V - 1)) (carry Z (V - 2))
      (carry Z (V - 3)) (A 1) (A 2)
      hZ1le hZ2le hHigh1Bound hHigh2Bound hHigh3Bound ht1 he1 ht2 he2 hTargets
    rcases hTail with ⟨hA1, hA2, hFirst, hSecond⟩
    have hFirstActual :
        (Z 1 = 2 ∧ carry Z 2 = 0 ∧ carry Z (V - 1) = 0) ∨
        (Z 1 = 11 ∧ carry Z 2 = 1 ∧ carry Z (V - 1) = 1) := by
      rcases hFirst with ⟨hZ1, hHigh1, hLow2⟩ | ⟨hZ1, hHigh1, hLow2⟩
      · exact Or.inl ⟨hZ1, hLow2Eq.trans hLow2, hHigh1⟩
      · exact Or.inr ⟨hZ1, hLow2Eq.trans hLow2, hHigh1⟩
    exact Or.inr (Or.inr ⟨⟨hA0, hA1, hA2⟩,
      Or.inr ⟨hWidth, hGrow, hZ0, hLow1, hFirstActual, hSecond, hHigh3Bound⟩⟩)

#print axioms physical_one_predecessor_six_heads

end P196.Prefix10176.OnePredecessorSixHeads
