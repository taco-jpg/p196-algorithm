import P196.Direct196Nongrowth.TerminalTenBadFifth
import P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow

/-! SOURCE_ONLY_UNCOMPILED.
The SAME G3=10,G4=8 terminal rows have E4=B4=D4=9.
The existing two-flat reverse-one classifier is applied at index5.
Retain both the complete seed and every actual inward carry. -/
namespace P196.Direct196Nongrowth.TerminalTenEightSixthProfiles

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTenBadFifth
open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenEightTerminalSeed (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  TenOrdinaryFourth g N ∧
  e 4 = 9 ∧ b 4 = 9 ∧ d 4 = 9 ∧
  carry g (N - 4) = 0 ∧
  carry g 5 = 0 ∧ carry e 5 = 0 ∧ carry b 5 = 0 ∧
  carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1

def TenEightSixthCases (g e b d a t x y : Nat) : Prop :=
  (g = 1 ∧ a = 0 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 6 ∧ a = 0 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 7 ∧ a = 0 ∧ e = 15 ∧ b = 10 + x ∧ d = 2 * x + y) ∨
  (g = 8 ∧ a = 0 ∧ e = 16 ∧ b = 12 + x ∧ d = 4 + 2 * x + y) ∨
  (g = 9 ∧ a = 0 ∧ t = 0 ∧ e = 17 ∧ b = 14 ∧ d = 8 + y ∧ x = 0) ∨
  (g = 10 ∧ a = 1 ∧ e = 9 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1) ∨
  (g = 15 ∧ a = 1 ∧ e = 14 ∧ b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1)

def TenEightTerminalResult (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  TenEightTerminalSeed g N ∧
  g 5 ≤ 15 ∧
  carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 ∧
  e 5 = g 5 % 10 + 8 + carry g (N - 5) ∧
  TwoFlatReverseOneLowCases (e 5) (b 5) (d 5)
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) ∧
  TenEightSixthCases (g 5) (e 5) (b 5) (d 5)
    (carry g (N - 5)) (carry g (N - 6))
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))

private theorem nine_low_seed_core
    (b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 9 + (9 + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1 := by
  rcases bit_cases x hx with hX | hX
  · have hB18 : b = 18 := by
      simpa only [hX, Nat.add_zero, Nat.reduceMod, Nat.reduceAdd] using hB
    have hD16 : d = 16 + y := by omega
    omega
  · have hB9 : b = 9 := by
      simpa only [hX, Nat.reduceAdd, Nat.reduceMod] using hB
    have hY : y = 1 := by omega
    have hD9 : d = 9 := by
      simpa only [hB9, hY, Nat.reduceAdd, Nat.reduceMod] using hD
    exact ⟨hB9, hD9, hX, hY⟩

theorem nine_low_seed
    (b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 9 + (9 + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    b = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1 := by
  exact nine_low_seed_core b d x y hx hy hB hD hLow

private theorem eight_sixth_cases_core
    (g e b d a t x y : Nat) (hg : g ≤ 15) (ht : t ≤ 1)
    (ha : a = (g + t) / 10)
    (he : e = g % 10 + 8 + a)
    (hCases : TwoFlatReverseOneLowCases e b d x y) :
    TenEightSixthCases g e b d a t x y := by
  rcases hCases with hNine | hFourteen | hFifteen | hSixteen | hSeventeen
  · obtain ⟨hE, hB, hD, hX, hY⟩ := hNine
    have hG : g = 1 ∨ g = 10 := by omega
    rcases hG with hOne | hTen
    · have hA : a = 0 := by omega
      exact Or.inl ⟨hOne, hA, hE, hB, hD, hX, hY⟩
    · have hA : a = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hTen, hA, hE, hB, hD, hX, hY⟩)))))
  · obtain ⟨hE, hB, hD, hX, hY⟩ := hFourteen
    have hG : g = 6 ∨ g = 15 := by omega
    rcases hG with hSix | hFifteen
    · have hA : a = 0 := by omega
      exact Or.inr (Or.inl ⟨hSix, hA, hE, hB, hD, hX, hY⟩)
    · have hA : a = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨hFifteen, hA, hE, hB, hD, hX, hY⟩)))))
  · obtain ⟨hE, hB, hD⟩ := hFifteen
    have hG : g = 7 := by omega
    have hA : a = 0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hG, hA, hE, hB, hD⟩))
  · obtain ⟨hE, hB, hD⟩ := hSixteen
    have hG : g = 8 := by omega
    have hA : a = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hG, hA, hE, hB, hD⟩)))
  · obtain ⟨hE, hB, hD, hX⟩ := hSeventeen
    have hG : g = 9 := by omega
    have hA : a = 0 := by omega
    have hT : t = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hG, hA, hT, hE, hB, hD, hX⟩))))

theorem ten_eight_sixth_cases
    (g e b d a t x y : Nat) (hg : g ≤ 15) (ht : t ≤ 1)
    (ha : a = (g + t) / 10)
    (he : e = g % 10 + 8 + a)
    (hCases : TwoFlatReverseOneLowCases e b d x y) :
    TenEightSixthCases g e b d a t x y := by
  exact eight_sixth_cases_core g e b d a t x y hg ht ha he hCases

private theorem indices (N : Nat) (hN : 6 ≤ N) :
    3 < N ∧ 4 < N ∧ 5 < N ∧ 4 < N + 1 ∧ 5 < N + 1 := by omega

private theorem eight_reverse_zero (x : Nat) (hx : x ≤ 1) :
    (8 + x) / 10 = 0 := by omega

private theorem eight_delay (x : Nat) (hx : x ≤ 1) :
    (8 + x) % 10 = 8 + x := by omega

theorem physical_ten_eight_terminal_seed
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 8)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    TenEightTerminalSeed g N := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h3N, h4N, _h5N, h4E, _h5E⟩ := indices N hN
  have hOrd := physical_ten_ordinary_fourth g N hg
    (Nat.le_trans (by decide : 5 ≤ 6) hN) hG2 hG3 hcG hEFlat
  have hGL4 : carry g 4 = 1 := hOrd.1
  have hEL4 : carry e 4 = 0 := hOrd.2.2.2.1
  have hBL4 : carry b 4 = 0 := hOrd.2.2.2.2
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hEB5Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBB5Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hGB4 : carry g (N - 4) = 0 := by
    have h : carry g (N - 4) = (8 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (eight_reverse_zero _ hGB5Bound)
  have hDelay4 : extended g N (N - 4) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 9 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hB4Emit : b 4 = 9 + (9 + carry e ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
  have hD4Emit : d 4 = b 4 % 10 + (b 4 + carry b ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL4, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 4 h4E hb.2.2.2.1 hBFlat
  obtain ⟨hB4, hD4Value, hEB5, hBB5⟩ := nine_low_seed
    (b 4) (d 4) (carry e ((N + 1) - 5)) (carry b ((N + 1) - 5))
    hEB5Bound hBB5Bound hB4Emit hD4Emit hD4
  have hGL5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hEL5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    simp only [hE4, hEL4, Nat.add_zero, Nat.reduceDiv]
  have hBL5 : carry b 5 = 0 := by
    change (b 4 + carry b 4) / 10 = 0
    simp only [hB4, hBL4, Nat.add_zero, Nat.reduceDiv]
  exact ⟨hOrd, hE4, hB4, hD4Value, hGB4, hGL5, hEL5, hBL5, hEB5, hBB5⟩

theorem physical_ten_eight_terminal_sixth
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 8)
    (hG5 : g 5 ≤ 15)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    TenEightTerminalResult g N := by
  have hSeed := physical_ten_eight_terminal_seed g N hg hN
    hG2 hG3 hG4 hcG hcE hcB hD4
  have hSaved := hSeed
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  obtain ⟨_h3N, h4N, h5N, _h4E, h5E⟩ := indices N hN
  obtain ⟨_hOrd, _hE4, _hB4, _hD4, _hGB4, hGL5, hEL5, hBL5, hEB5, hBB5⟩ := hSeed
  have hELow5 : carry e 5 = 0 := hEL5
  have hBLow5 : carry b 5 = 0 := hBL5
  have hEBack5 : carry e ((N + 1) - 5) = 1 := hEB5
  have hBBack5 : carry b ((N + 1) - 5) = 1 := hBB5
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hReverse5 : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hDelay5 : extended g N (N - 5) = 8 + carry g (N - 5) := by
    have h : extended g N (N - 5) = (8 + carry g (N - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        folded_delay_update g N 4 h4N hg.2.2.2.1
    exact h.trans (eight_delay _ hGB5Bound)
  have hE5 : e 5 = g 5 % 10 + 8 + carry g (N - 5) := by
    simpa only [hGL5, Nat.add_zero, hDelay5, ← Nat.add_assoc] using
      folded_emission_overflow g N 5 h5N hcG
  have hTwo : TwoFlatReverseOneLowCases (e 5) (b 5) (d 5)
      (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) :=
    physical_two_flat_reverse_one_low e (N + 1) 5 he h5E hEFlat hBFlat
      hELow5 hBLow5 hEBack5 hBBack5 hD5
  have hCases := ten_eight_sixth_cases (g 5) (e 5) (b 5) (d 5)
    (carry g (N - 5)) (carry g (N - 6))
    (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))
    hG5 hGB6Bound hReverse5 hE5 hTwo
  exact ⟨hSaved, hG5, hReverse5, hE5, hTwo, hCases⟩

#print axioms nine_low_seed
#print axioms ten_eight_sixth_cases
#print axioms physical_ten_eight_terminal_seed
#print axioms physical_ten_eight_terminal_sixth
end P196.Direct196Nongrowth.TerminalTenEightSixthProfiles
