import P196.Foundations.LychrelDigitSums

/-! A current-column compatibility consequence for a nongrowing P row followed
by a growing O row. All following reflected carries remain free except for the
relations in the conclusion. The original first-I history supplies this inlet
at column6 for P=[8,14,13,9,4,2], O=[17,9,7,9,9,5],
N=[8,7,17,16,18,14], and its retained preceding M row. -/
namespace P196.Direct196Nongrowth.NOPQMixedSixthProfiles
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def NineProfiles (p o n b c : Nat) : Prop :=
  (p = 10 ∧ o = 0 ∧ n = 5 ∧ b = 0 ∧ c = 0) ∨
  (p = 10 ∧ o = 1 ∧ n = 6 ∧ b = 1 ∧ c = 0) ∨
  (p = 11 ∧ o = 2 ∧ n = 7 ∧ b = 0 ∧ c = 0) ∨
  (p = 11 ∧ o = 3 ∧ n = 8 ∧ b = 1 ∧ c = 0) ∨
  (p = 12 ∧ o = 4 ∧ n = 9 ∧ b = 0 ∧ c = 0) ∨
  (p = 15 ∧ o = 10 ∧ n = 6 ∧ b = 0 ∧ c = 1) ∨
  (p = 15 ∧ o = 11 ∧ n = 7 ∧ b = 1 ∧ c = 1) ∨
  (p = 16 ∧ o = 12 ∧ n = 8 ∧ b = 0 ∧ c = 1) ∨
  (p = 16 ∧ o = 13 ∧ n = 9 ∧ b = 1 ∧ c = 1)

private theorem mixed_column_profiles
    (p o n b c a d e : Nat)
    (hp : p ≤ 18) (ho : o ≤ 18) (hb : b ≤ 1) (hd : d ≤ 1)
    (hPn : e = p / 10) (hPb : 1 = (p + b) / 10)
    (hOn : c = o / 10) (hOb : a = (o + d) / 10)
    (hPair : o + 10 * (e + 1) = 2 * p + b)
    (hGrow : n + 10 * c = o + 5 + a) (hn : n ≤ 9) :
    e = 1 ∧ a = c ∧ NineProfiles p o n b c := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he | he
  · have hpNine : p = 9 := by omega
    have hbOne : b = 1 := by omega
    have hoNine : o = 9 := by omega
    omega
  · have hSame : a = c := by
      rcases hcCases with hc | hc <;> omega
    refine ⟨he, hSame, ?_⟩
    rcases hbCases with hb0 | hb1 <;>
      rcases hcCases with hc0 | hc1 <;>
      unfold NineProfiles <;> omega

/-- A physical SAME-row profile. No following map or guard is assumed. -/
theorem nongrowing_growing_five_small_profiles
    (p o n : Nat → Nat) (W i : Nat)
    (hp : Admissible W p) (ho : Admissible W o)
    (hn : Admissible (W + 1) n)
    (hi0 : 0 < i) (hi : i < W)
    (hPZero : carry p W = 0) (hOGrow : carry o W = 1)
    (hPO : nextColumns p W i = o i)
    (hON : nextColumns o W i = n i)
    (hPorts : carry p i = 0 ∧ carry p (W - i) = 1 ∧
      carry o i = 0 ∧ o (i - 1) = 5 ∧
      carry o (W - i + 1) = 0 ∧ carry n (W + 1 - i) = 0) :
    carry p (i + 1) = 1 ∧
    carry o (W - i) = carry o (i + 1) ∧
    NineProfiles (p i) (o i) (n i)
      (carry p (W - 1 - i)) (carry o (i + 1)) := by
  obtain ⟨hPLow, hPBack, hOLow, hOPrev, hOBackPrev, hNBack⟩ := hPorts
  have hpBound := hp.2.2.1 i hi
  have hoBound := ho.2.2.1 i hi
  have hpBackBound := carry_bounded p W hp.2.2.1 (W - 1 - i) (by omega)
  have hoBackBound := carry_bounded o W ho.2.2.1 (W - 1 - i) (by omega)
  have hPCols := folded_carry_transition p W i hi hp.2.2.2.1
  have hOCols := folded_carry_transition o W i hi ho.2.2.2.1
  have hNCols := folded_carry_transition n (W + 1) i (by omega) hn.2.2.2.1
  have hPn : carry p (i + 1) = p i / 10 := by
    simpa only [hPLow, Nat.add_zero] using hPCols.1
  have hPb : 1 = (p i + carry p (W - 1 - i)) / 10 := by
    simpa only [hPBack] using hPCols.2
  have hOn : carry o (i + 1) = o i / 10 := by
    simpa only [hOLow, Nat.add_zero] using hOCols.1
  have hNBackZero : 0 =
      (n i + carry n (W + 1 - 1 - i)) / 10 := by
    simpa only [hNBack] using hNCols.2
  have hNSmall : n i ≤ 9 := by omega
  have hPBalance := next_column_no_overflow p W i hi hp.2.2.2.1 hPZero
  rw [hPO, hPLow, hPBack] at hPBalance
  have hOBalance := next_column_overflow_interior o W i hi0 hi ho.2.2.2.1 hOGrow
  rw [hON, hOLow, hOPrev, hOBackPrev] at hOBalance
  exact mixed_column_profiles
    (p i) (o i) (n i) (carry p (W - 1 - i))
    (carry o (i + 1)) (carry o (W - i))
    (carry o (W - 1 - i)) (carry p (i + 1))
    hpBound hoBound hpBackBound hoBackBound hPn hPb hOn hOCols.2
    (by omega) (by omega) hNSmall

end P196.Direct196Nongrowth.NOPQMixedSixthProfiles
