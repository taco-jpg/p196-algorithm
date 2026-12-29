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

private theorem growing_five_small_split
    (o n c a d : Nat) (ho : o ≤ 18) (hd : d ≤ 1)
    (hOn : c = o / 10) (hOb : a = (o + d) / 10)
    (hGrow : n + 10 * c = o + 5 + a) (hn : n ≤ 9) :
    (c = 0 ∧ a = 0 ∧ o ≤ 4 ∧ n = o + 5) ∨
    (c = 1 ∧ a = 1 ∧ 10 ≤ o ∧ o ≤ 13 ∧ n + 4 = o) := by
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with hc | hc
  · have ho4 : o ≤ 4 := by omega
    have ha : a = 0 := by omega
    exact Or.inl ⟨hc, ha, ho4, by omega⟩
  · have ho10 : 10 ≤ o := by omega
    have ha : a = 1 := by omega
    exact Or.inr ⟨hc, ha, ho10, by omega, by omega⟩

private theorem predecessor_output_one
    (p o b e : Nat) (hp : p ≤ 18) (hb : b ≤ 1)
    (hPn : e = p / 10) (hPb : 1 = (p + b) / 10)
    (hPair : o + 10 * (e + 1) = 2 * p + b)
    (hGap : o ≤ 4 ∨ 10 ≤ o) : e = 1 := by
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he | he
  · have hp9 : p = 9 := by omega
    have hb1 : b = 1 := by omega
    have ho9 : o = 9 := by omega
    rcases hGap with hLow | hHigh <;> omega
  · exact he

private theorem low_linear_profiles
    (p o n b : Nat) (hb : b ≤ 1)
    (hPair : o + 20 = 2 * p + b) (ho : o ≤ 4)
    (hn : n = o + 5) : NineProfiles p o n b 0 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · have hpCases : p = 10 ∨ p = 11 ∨ p = 12 := by omega
    rcases hpCases with hp10 | hp11 | hp12
    · have ho0 : o = 0 := by omega
      have hn5 : n = 5 := by omega
      simp [NineProfiles, hp10, ho0, hn5, hb0]
    · have ho2 : o = 2 := by omega
      have hn7 : n = 7 := by omega
      simp [NineProfiles, hp11, ho2, hn7, hb0]
    · have ho4 : o = 4 := by omega
      have hn9 : n = 9 := by omega
      simp [NineProfiles, hp12, ho4, hn9, hb0]
  · have hpCases : p = 10 ∨ p = 11 := by omega
    rcases hpCases with hp10 | hp11
    · have ho1 : o = 1 := by omega
      have hn6 : n = 6 := by omega
      simp [NineProfiles, hp10, ho1, hn6, hb1]
    · have ho3 : o = 3 := by omega
      have hn8 : n = 8 := by omega
      simp [NineProfiles, hp11, ho3, hn8, hb1]

private theorem high_linear_profiles
    (p o n b : Nat) (hb : b ≤ 1)
    (hPair : o + 20 = 2 * p + b) (ho10 : 10 ≤ o) (ho13 : o ≤ 13)
    (hn : n + 4 = o) : NineProfiles p o n b 1 := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · have hpCases : p = 15 ∨ p = 16 := by omega
    rcases hpCases with hp15 | hp16
    · have ho10Eq : o = 10 := by omega
      have hn6 : n = 6 := by omega
      simp [NineProfiles, hp15, ho10Eq, hn6, hb0]
    · have ho12 : o = 12 := by omega
      have hn8 : n = 8 := by omega
      simp [NineProfiles, hp16, ho12, hn8, hb0]
  · have hpCases : p = 15 ∨ p = 16 := by omega
    rcases hpCases with hp15 | hp16
    · have ho11 : o = 11 := by omega
      have hn7 : n = 7 := by omega
      simp [NineProfiles, hp15, ho11, hn7, hb1]
    · have ho13Eq : o = 13 := by omega
      have hn9 : n = 9 := by omega
      simp [NineProfiles, hp16, ho13Eq, hn9, hb1]

private theorem mixed_column_profiles
    (p o n b c a d e : Nat)
    (hp : p ≤ 18) (ho : o ≤ 18) (hb : b ≤ 1) (hd : d ≤ 1)
    (hPn : e = p / 10) (hPb : 1 = (p + b) / 10)
    (hOn : c = o / 10) (hOb : a = (o + d) / 10)
    (hPair : o + 10 * (e + 1) = 2 * p + b)
    (hGrow : n + 10 * c = o + 5 + a) (hn : n ≤ 9) :
    e = 1 ∧ a = c ∧ NineProfiles p o n b c := by
  have hs := growing_five_small_split o n c a d ho hd hOn hOb hGrow hn
  have hGap : o ≤ 4 ∨ 10 ≤ o := by
    rcases hs with h0 | h1
    · exact Or.inl h0.2.2.1
    · exact Or.inr h1.2.2.1
  have he := predecessor_output_one p o b e hp hb hPn hPb hPair hGap
  have hLinear : o + 20 = 2 * p + b := by
    simpa only [he] using hPair
  rcases hs with h0 | h1
  · obtain ⟨hc, ha, ho4, hnEq⟩ := h0
    refine ⟨he, ha.trans hc.symm, ?_⟩
    have hRows := low_linear_profiles p o n b hb hLinear ho4 hnEq
    simpa only [hc] using hRows
  · obtain ⟨hc, ha, ho10, ho13, hnEq⟩ := h1
    refine ⟨he, ha.trans hc.symm, ?_⟩
    have hRows := high_linear_profiles p o n b hb hLinear ho10 ho13 hnEq
    simpa only [hc] using hRows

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


/-- The original-history B row supplies every bit used by the general profile.
Only three current SAME maps and the retained N-to-M fifth value are needed. -/
theorem sixth_profiles_from_retained_B
    (p o n : Nat → Nat) (W : Nat)
    (hp : Admissible W p) (ho : Admissible W o)
    (hn : Admissible (W + 1) n) (hW : 6 < W)
    (hPZero : carry p W = 0) (hOGrow : carry o W = 1)
    (hNZero : carry n (W + 1) = 0)
    (hPO5 : nextColumns p W 5 = o 5)
    (hPO6 : nextColumns p W 6 = o 6)
    (hON6 : nextColumns o W 6 = n 6)
    (hNM5 : nextColumns n (W + 1) 5 = 9)
    (hValues : p 4 = 4 ∧ p 5 = 2 ∧ o 5 = 5 ∧ n 4 = 18 ∧ n 5 = 14) :
    carry p 7 = 1 ∧ carry o (W - 6) = carry o 7 ∧
    NineProfiles (p 6) (o 6) (n 6) (carry p (W - 7)) (carry o 7) := by
  obtain ⟨hp4, hp5, ho5, hn4, hn5⟩ := hValues
  have hp4Bit := carry_bounded p W hp.2.2.1 4 (by omega)
  have hp5Carry : carry p 5 = 0 := by
    change (p 4 + carry p 4) / 10 = 0
    rw [hp4]
    omega
  have hp6Carry : carry p 6 = 0 := by
    change (p 5 + carry p 5) / 10 = 0
    rw [hp5, hp5Carry]
  have hpBack6Bit := carry_bounded p W hp.2.2.1 (W - 6) (by omega)
  have hpFold := folded_carry_transition p W 5 (by omega) hp.2.2.2.1
  have hIndexP : W - 1 - 5 = W - 6 := by omega
  rw [hp5, hIndexP] at hpFold
  have hpBack5 : carry p (W - 5) = 0 := by
    have heq := hpFold.2
    omega
  have hpBalance := next_column_no_overflow p W 5 (by omega) hp.2.2.2.1 hPZero
  rw [hPO5, ho5, hp6Carry, hpBack5, hp5, hp5Carry, hIndexP] at hpBalance
  have hpBack6 : carry p (W - 6) = 1 := by omega
  have ho5Bit := carry_bounded o W ho.2.2.1 5 (by omega)
  have ho6Carry : carry o 6 = 0 := by
    change (o 5 + carry o 5) / 10 = 0
    rw [ho5]
    omega
  have hoBack6Bit := carry_bounded o W ho.2.2.1 (W - 6) (by omega)
  have hoFold := folded_carry_transition o W 5 (by omega) ho.2.2.2.1
  rw [ho5, hIndexP] at hoFold
  have hoBack5 : carry o (W - 5) = 0 := by
    have heq := hoFold.2
    omega
  have hn4Bit := carry_bounded n (W + 1) hn.2.2.1 4 (by omega)
  have hn5Carry : carry n 5 = 1 := by
    change (n 4 + carry n 4) / 10 = 1
    rw [hn4]
    omega
  have hn6Carry : carry n 6 = 1 := by
    change (n 5 + carry n 5) / 10 = 1
    rw [hn5, hn5Carry]
  have hnBack6Bit := carry_bounded n (W + 1) hn.2.2.1 (W + 1 - 6) (by omega)
  have hnFold := folded_carry_transition n (W + 1) 5 (by omega) hn.2.2.2.1
  have hIndexN : W + 1 - 1 - 5 = W + 1 - 6 := by omega
  rw [hn5, hIndexN] at hnFold
  have hnBack5 : carry n (W + 1 - 5) = 1 := by
    have heq := hnFold.2
    omega
  have hnBalance := next_column_no_overflow n (W + 1) 5
    (by omega) hn.2.2.2.1 hNZero
  rw [hNM5, hn6Carry, hnBack5, hn5, hn5Carry, hIndexN] at hnBalance
  have hnBack6 : carry n (W + 1 - 6) = 0 := by omega
  have hPrev : W - 6 + 1 = W - 5 := by omega
  have hAfter : W - 1 - 6 = W - 7 := by omega
  have h := nongrowing_growing_five_small_profiles
    p o n W 6 hp ho hn (by decide) hW hPZero hOGrow hPO6 hON6
    ⟨hp6Carry, hpBack6, ho6Carry, ho5, by simpa only [hPrev] using hoBack5, hnBack6⟩
  simpa only [hAfter] using h

end P196.Direct196Nongrowth.NOPQMixedSixthProfiles
