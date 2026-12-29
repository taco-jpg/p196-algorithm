import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

/-! SOURCE_ONLY_UNCOMPILED.
On the SAME growing G with G2=9,G3=10, the two following flat rows
have ordinary carry4 zero. The existing two-flat bad-value theorem
then excludes G4=2,7,11,16 when the original final column4 is low. -/
namespace P196.Direct196Nongrowth.TerminalTenBadFifth

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenOrdinaryFourth (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧
  e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0

private theorem ten_bad_core
    (x y a b : Nat) (hb : b ≤ 1)
    (ha : a = (x + b) / 10)
    (he : y + 10 * ((x + 1) / 10 + 1) = x + 11 + a)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 16) :
    y = 3 ∨ y = 8 := by
  rcases hx with rfl | rfl | rfl | rfl
  · have ha0 : a = 0 := by omega
    rw [ha0] at he
    exact Or.inl (by omega)
  · have ha0 : a = 0 := by omega
    rw [ha0] at he
    exact Or.inr (by omega)
  · have ha1 : a = 1 := by omega
    rw [ha1] at he
    exact Or.inl (by omega)
  · have ha1 : a = 1 := by omega
    rw [ha1] at he
    exact Or.inr (by omega)

theorem ten_bad_fourth_values
    (x y a b : Nat) (hb : b ≤ 1)
    (ha : a = (x + b) / 10)
    (he : y + 10 * ((x + 1) / 10 + 1) = x + 11 + a)
    (hx : x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 16) :
    y = 3 ∨ y = 8 := by
  exact ten_bad_core x y a b hb ha he hx

private theorem active_indices (N : Nat) (hN : 5 ≤ N) :
    2 < N ∧ 3 < N ∧ 4 < N ∧ 3 ≤ N ∧
    3 < N + 1 ∧ 4 < N + 1 ∧
    N + 1 - 4 = N - 3 ∧ N - 4 + 1 = N - 3 := by omega

private theorem ten_quotient_one (x : Nat) (hx : x ≤ 1) :
    (10 + x) / 10 = 1 := by omega

private theorem ten_remainder (x : Nat) (hx : x ≤ 1) :
    (10 + x) % 10 = x := by omega

private theorem small_carry_zero (a c : Nat) (ha : a ≤ 4) (hc : c ≤ 1) :
    (a + c) / 10 = 0 := by omega

private theorem small_flat_bound
    (a l x b : Nat) (ha : a ≤ 1) (hl : l ≤ 1) (hx : x ≤ 1)
    (hb : b = (a + l) % 10 + (a + x) % 10) : b ≤ 4 := by omega

private theorem low_excludes_twelve (d : Nat) (hLow : d ≤ 9) (hHigh : 12 ≤ d) :
    False := by omega

theorem physical_ten_ordinary_fourth
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0) :
    TenOrdinaryFourth g N := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2N, h3N, _h4N, h3Le, h3Next, _h4Next, _hNext4, _hSub4⟩ :=
    active_indices N hN
  have hGL3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hGB4Bound := carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4)
  have hEL3Bound := carry_bounded e (N + 1) he.2.2.1 3
    (Nat.le_trans h3Le (Nat.le_succ N))
  have hEB4Bound := carry_bounded e (N + 1) he.2.2.1 ((N + 1) - 4)
    (Nat.sub_le (N + 1) 4)
  have hBL3Bound := carry_bounded b (N + 1) hb.2.2.1 3
    (Nat.le_trans h3Le (Nat.le_succ N))
  have hGL4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3]
    exact ten_quotient_one _ hGL3Bound
  have hGB3 : carry g (N - 3) = 1 := by
    have h : carry g (N - 3) = (10 + carry g (N - 4)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG3] using
        (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
    exact h.trans (ten_quotient_one _ hGB4Bound)
  have hDelay3 : extended g N (N - 3) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG2, hGB3, Nat.reduceMod] using
      folded_delay_update g N 2 h2N hg.2.2.2.1
  have hE3 : e 3 = carry g 3 := by
    simpa only [hG3, hDelay3, ten_remainder _ hGL3Bound, Nat.add_zero] using
      folded_emission_overflow g N 3 h3N hcG
  have hE3Bound : e 3 ≤ 1 := by
    rw [hE3]
    exact hGL3Bound
  have hEL4 : carry e 4 = 0 := by
    change (e 3 + carry e 3) / 10 = 0
    exact small_carry_zero _ _
      (Nat.le_trans hE3Bound (by decide : 1 ≤ 4)) hEL3Bound
  have hB3 : b 3 = (e 3 + carry e 3) % 10 +
      (e 3 + carry e ((N + 1) - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow e (N + 1) 3 h3Next he.2.2.2.1 hEFlat
  have hB3Bound : b 3 ≤ 4 :=
    small_flat_bound _ _ _ _ hE3Bound hEL3Bound hEB4Bound hB3
  have hBL4 : carry b 4 = 0 := by
    change (b 3 + carry b 3) / 10 = 0
    exact small_carry_zero _ _ hB3Bound hBL3Bound
  exact ⟨hGL4, hGB3, hE3, hEL4, hBL4⟩

theorem physical_ten_bad_fifth_restrictions
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    TenOrdinaryFourth g N ∧
    g 4 ≠ 2 ∧ g 4 ≠ 7 ∧ g 4 ≠ 11 ∧ g 4 ≠ 16 := by
  have hPorts := physical_ten_ordinary_fourth g N hg hN hG2 hG3 hcG hcE
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hLowG4 : carry g 4 = 1 := hPorts.1
  have hBackG3 : carry g (N - 3) = 1 := hPorts.2.1
  have hLowE4 : carry e 4 = 0 := hPorts.2.2.2.1
  have hLowB4 : carry b 4 = 0 := hPorts.2.2.2.2
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨_h2N, _h3N, h4N, _h3Le, _h3Next, h4Next, hNext4, hSub4⟩ :=
    active_indices N hN
  have hReverseG4 : carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
  have hLowG5 : carry g 5 = (g 4 + 1) / 10 := by
    change (g 4 + carry g 4) / 10 = (g 4 + 1) / 10
    rw [hLowG4]
  have hEmitE4 := next_column_overflow_interior g N 4 (by decide : 0 < 4)
    h4N hg.2.2.2.1 hcG
  change e 4 + 10 * (carry g 5 + carry g (N - 4 + 1)) =
    g 4 + g 3 + carry g 4 + carry g (N - 4) at hEmitE4
  have hEBalance : e 4 + 10 * ((g 4 + 1) / 10 + 1) =
      g 4 + 11 + carry g (N - 4) := by
    simpa only [hSub4, hBackG3, hLowG5, hG3, hLowG4,
      Nat.add_assoc (g 4) 10 1, Nat.reduceAdd] using hEmitE4
  have hLowE5 : carry e 5 = e 4 / 10 := by
    change (e 4 + carry e 4) / 10 = e 4 / 10
    rw [hLowE4, Nat.add_zero]
  have hLowB5 : carry b 5 = b 4 / 10 := by
    change (b 4 + carry b 4) / 10 = b 4 / 10
    rw [hLowB4, Nat.add_zero]
  have hReverseE4 : carry e (N - 3) = (e 4 + carry e (N - 4)) / 10 := by
    simpa only [hNext4, Nat.add_sub_cancel] using
      (folded_carry_transition e (N + 1) 4 h4Next he.2.2.2.1).2
  have hReverseB4 : carry b (N - 3) = (b 4 + carry b (N - 4)) / 10 := by
    simpa only [hNext4, Nat.add_sub_cancel] using
      (folded_carry_transition b (N + 1) 4 h4Next hb.2.2.2.1).2
  have hEmitB4 := next_column_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hEFlat
  change b 4 + 10 * (carry e 5 + carry e (N + 1 - 4)) =
    2 * e 4 + carry e 4 + carry e (N + 1 - 1 - 4) at hEmitB4
  have hBBalance : b 4 + 10 * (e 4 / 10 + (e 4 + carry e (N - 4)) / 10) =
      2 * e 4 + carry e (N - 4) := by
    simpa only [hNext4, Nat.add_sub_cancel, hLowE5, hReverseE4,
      hLowE4, Nat.add_zero] using hEmitB4
  have hEmitD4 := next_column_no_overflow b (N + 1) 4 h4Next hb.2.2.2.1 hBFlat
  change rawD 4 + 10 * (carry b 5 + carry b (N + 1 - 4)) =
    2 * b 4 + carry b 4 + carry b (N + 1 - 1 - 4) at hEmitD4
  have hDBalance : rawD 4 + 10 * (b 4 / 10 + (b 4 + carry b (N - 4)) / 10) =
      2 * b 4 + carry b (N - 4) := by
    simpa only [hNext4, Nat.add_sub_cancel, hLowB5, hReverseB4,
      hLowB4, Nat.add_zero] using hEmitD4
  have hForbidden : ¬ (g 4 = 2 ∨ g 4 = 7 ∨ g 4 = 11 ∨ g 4 = 16) := by
    intro hBad
    have hEBad := ten_bad_fourth_values (g 4) (e 4) (carry g (N - 4))
      (carry g (N - 5))
      (carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5))
      hReverseG4 hEBalance hBad
    have hEBadWide : e 4 = 3 ∨ e 4 = 8 ∨ e 4 = 13 ∨ e 4 = 18 :=
      hEBad.elim Or.inl (fun h => Or.inr (Or.inl h))
    have hDHigh := two_flat_bad_values (e 4) (b 4) (rawD 4)
      (carry e (N - 4)) (carry b (N - 4))
      (carry_bounded e (N + 1) he.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
      (carry_bounded b (N + 1) hb.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
      hEBadWide hBBalance hDBalance
    exact low_excludes_twelve (rawD 4) hD4 hDHigh
  exact ⟨hPorts,
    fun h => hForbidden (Or.inl h),
    fun h => hForbidden (Or.inr (Or.inl h)),
    fun h => hForbidden (Or.inr (Or.inr (Or.inl h))),
    fun h => hForbidden (Or.inr (Or.inr (Or.inr h)))⟩

#print axioms ten_bad_fourth_values
#print axioms physical_ten_ordinary_fourth
#print axioms physical_ten_bad_fifth_restrictions
end P196.Direct196Nongrowth.TerminalTenBadFifth
