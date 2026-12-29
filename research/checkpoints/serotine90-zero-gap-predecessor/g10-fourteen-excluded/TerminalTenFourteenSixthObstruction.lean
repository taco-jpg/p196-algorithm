import P196.Direct196Nongrowth.TerminalTenBadFifth

/-! SOURCE_ONLY_UNCOMPILED.
The SAME terminal G/E/B/D rows with G3=10,G4=14,G5 in16/17
contradict low final columns5 and6. The ordinary-column4 provider is
reused. No reflected carry is chosen independently. -/
namespace P196.Direct196Nongrowth.TerminalTenFourteenSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalTenBadFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem twelve_thirteen_low_core
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 12 ∨ e = 13)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = (b + 1) % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    e = 12 ∧ x = 0 ∧ b = 4 ∧ y = 0 ∧ d = 9 := by
  rcases hE with rfl | rfl
  · have hBForm : b = 4 + x := by omega
    have hDForm : d = 2 * b + 1 + y := by omega
    have hX : x = 0 := by omega
    have hB4 : b = 4 := by omega
    have hY : y = 0 := by omega
    have hD9 : d = 9 := by omega
    exact ⟨rfl, hX, hB4, hY, hD9⟩
  · have hBForm : b = 6 + x := by omega
    have hDForm : d = 2 * b + 1 + y := by omega
    omega

theorem twelve_thirteen_low_fifth_ports
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 12 ∨ e = 13)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = (b + 1) % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    e = 12 ∧ x = 0 ∧ b = 4 ∧ y = 0 ∧ d = 9 := by
  exact twelve_thirteen_low_core e b d x y hx hy hE hB hD hLow

private theorem low_one_zero_small_core
    (e b d x y : Nat) (hLower : 6 ≤ e)
    (hEBack : 0 = (e + x) / 10)
    (hBBack : 0 = (b + y) / 10)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10) (hLow : d ≤ 9) : False := by
  have hE9 : e ≤ 9 := by omega
  have hB9 : b ≤ 9 := by omega
  by_cases hE8 : e ≤ 8
  · have hBForm : b = 2 * e + 1 + x := by omega
    omega
  · have hENine : e = 9 := by omega
    have hX : x = 0 := by omega
    have hBNine : b = 9 := by
      simpa only [hENine, hX, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hB
    have hY : y = 0 := by omega
    have hDEighteen : d = 18 := by
      simpa only [hBNine, hY, Nat.add_zero, Nat.reduceMod, Nat.reduceAdd] using hD
    omega

theorem low_one_zero_small_seventh_impossible
    (e b d x y : Nat) (hLower : 6 ≤ e)
    (hEBack : 0 = (e + x) / 10)
    (hBBack : 0 = (b + y) / 10)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10) (hLow : d ≤ 9) : False := by
  exact low_one_zero_small_core e b d x y hLower hEBack hBBack hB hD hLow

private theorem indices (N : Nat) (hN : 7 ≤ N) :
    3 < N ∧ 4 < N ∧ 5 < N ∧ 6 < N ∧
    4 < N + 1 ∧ 5 < N + 1 ∧ 6 < N + 1 := by omega

private theorem fourteen_reverse_one (x : Nat) (hx : x ≤ 1) :
    (14 + x) / 10 = 1 := by omega

private theorem high_reverse_one (a x : Nat) (hx : x ≤ 1)
    (ha : a = 16 ∨ a = 17) : (a + x) / 10 = 1 := by
  rcases ha with rfl | rfl <;> omega

private theorem twelve_thirteen_reverse_one (a x : Nat) (hx : x ≤ 1)
    (ha : a = 12 ∨ a = 13) : (a + x) / 10 = 1 := by
  rcases ha with rfl | rfl <;> omega

private theorem delayed_five_range (a e : Nat)
    (ha : a = 16 ∨ a = 17) (he : e = (a + 1) % 10 + 5) :
    e = 12 ∨ e = 13 := by
  rcases ha with rfl | rfl <;> omega

private theorem high_delay_lower (a x : Nat) (hx : x ≤ 1)
    (ha : a = 16 ∨ a = 17) : 6 ≤ (a + x) % 10 := by
  rcases ha with rfl | rfl <;> omega

private theorem emission_lower (a b c : Nat) (h : c = a + b) (hb : 6 ≤ b) :
    6 ≤ c := by omega

theorem physical_ten_fourteen_sixth_terminal_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 14)
    (hG5 : g 5 = 16 ∨ g 5 = 17)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9)
    (hD6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 ≤ 9) :
    False := by

  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h3N, h4N, h5N, h6N, h4E, h5E, h6E⟩ := indices N hN
  have hOrd := physical_ten_ordinary_fourth g N hg
    (Nat.le_trans (by decide : 5 ≤ 7) hN) hG2 hG3 hcG hEFlat
  have hGL4 : carry g 4 = 1 := hOrd.1
  have hEL4 : carry e 4 = 0 := hOrd.2.2.2.1
  have hBL4 : carry b 4 = 0 := hOrd.2.2.2.2
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hEB6Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBB6Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hGB4 : carry g (N - 4) = 1 := by
    have h : carry g (N - 4) = (14 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (fourteen_reverse_one _ hGB5Bound)
  have hDelay4 : extended g N (N - 4) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 6 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hGL5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hEL5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    simp only [hE4, hEL4, Nat.add_zero, Nat.reduceDiv]
  have hGB5 : carry g (N - 5) = 1 := by
    have h : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
    exact h.trans (high_reverse_one _ _ hGB6Bound hG5)
  have hDelay5 : extended g N (N - 5) = 5 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4, hGB5, Nat.reduceMod] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hE5Emit : e 5 = (g 5 + 1) % 10 + 5 := by
    simpa only [hGL5, hDelay5] using
      folded_emission_overflow g N 5 h5N hcG
  have hE5Range : e 5 = 12 ∨ e 5 = 13 := delayed_five_range _ _ hG5 hE5Emit
  have hEB5 : carry e ((N + 1) - 5) = 1 := by
    have h : carry e ((N + 1) - 5) =
        (e 5 + carry e ((N + 1) - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).2
    exact h.trans (twelve_thirteen_reverse_one _ _ hEB6Bound hE5Range)
  have hB4 : b 4 = 13 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4, hEB5,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
  have hBL5 : carry b 5 = 1 := by
    change (b 4 + carry b 4) / 10 = 1
    simp only [hB4, hBL4, Nat.add_zero, Nat.reduceDiv]
  have hB5Emit : b 5 = e 5 % 10 +
      (e 5 + carry e ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5E he.2.2.2.1 hEFlat
  have hD5Emit : nextColumns b (N + 1) 5 =
      (b 5 + 1) % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL5] using
      folded_emission_no_overflow b (N + 1) 5 h5E hb.2.2.2.1 hBFlat
  obtain ⟨hE5, hEB6, hB5, hBB6, _hD5Value⟩ :=
    twelve_thirteen_low_fifth_ports (e 5) (b 5) (nextColumns b (N + 1) 5)
      (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))
      hEB6Bound hBB6Bound hE5Range hB5Emit hD5Emit hD5
  have hEL6 : carry e 6 = 1 := by
    change (e 5 + carry e 5) / 10 = 1
    simp only [hE5, hEL5, Nat.add_zero, Nat.reduceDiv]
  have hBL6 : carry b 6 = 0 := by
    change (b 5 + carry b 5) / 10 = 0
    simp only [hB5, hBL5, Nat.reduceAdd, Nat.reduceDiv]
  have hDelay6 : extended g N (N - 6) =
      (g 5 + carry g (N - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hDelay6Lower : 6 ≤ extended g N (N - 6) := by
    rw [hDelay6]
    exact high_delay_lower _ _ hGB6Bound hG5
  have hE6Emit : e 6 = (g 6 + carry g 6) % 10 + extended g N (N - 6) :=
    folded_emission_overflow g N 6 h6N hcG
  have hE6Lower : 6 ≤ e 6 := emission_lower _ _ _ hE6Emit hDelay6Lower
  have hE6Back : 0 = (e 6 + carry e ((N + 1) - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB6] using
      (folded_carry_transition e (N + 1) 6 h6E he.2.2.2.1).2
  have hB6Back : 0 = (b 6 + carry b ((N + 1) - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBB6] using
      (folded_carry_transition b (N + 1) 6 h6E hb.2.2.2.1).2
  have hB6Emit : b 6 = (e 6 + 1) % 10 +
      (e 6 + carry e ((N + 1) - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL6] using
      folded_emission_no_overflow e (N + 1) 6 h6E he.2.2.2.1 hEFlat
  have hD6Emit : nextColumns b (N + 1) 6 =
      b 6 % 10 + (b 6 + carry b ((N + 1) - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL6, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 6 h6E hb.2.2.2.1 hBFlat
  exact low_one_zero_small_seventh_impossible (e 6) (b 6)
    (nextColumns b (N + 1) 6)
    (carry e ((N + 1) - 7)) (carry b ((N + 1) - 7))
    hE6Lower hE6Back hB6Back hB6Emit hD6Emit hD6

#print axioms twelve_thirteen_low_fifth_ports
#print axioms low_one_zero_small_seventh_impossible
#print axioms physical_ten_fourteen_sixth_terminal_impossible
end P196.Direct196Nongrowth.TerminalTenFourteenSixthObstruction
