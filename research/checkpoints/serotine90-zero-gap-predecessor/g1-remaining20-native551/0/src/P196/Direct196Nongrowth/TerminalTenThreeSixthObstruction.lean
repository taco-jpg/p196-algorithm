import Lean
import P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts

/-! SOURCE_ONLY_UNCOMPILED.
At original G2/G3/G4=9/10/3 the existing low D4 forces E5=9,
reverseE6=1 and G5=6 or15. If G5=6 and G6<=1, the next original
growing emission contradicts that SAME reverse E6 carry. -/
namespace P196.Direct196Nongrowth.TerminalTenThreeSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedTenTwelve[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem three_to_twelve_emission
    (a A e z b w : Nat) (_ha : a ≤ 18) (hA : A ≤ 1)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hE : e = a % 10 + (3 + A))
    (hB : b = e % 10 + (e + z) % 10)
    (hBackB : 1 = (b + w) / 10) :
    e = (a + 1) % 10 + (2 + A) := by
  have hNotNine : a ≠ 9 := by
    intro hNine
    have hRange : 12 ≤ e ∧ e ≤ 13 := by
      simp only [hNine, Nat.reduceMod] at hE
      omega
    have hM1 : e % 10 = e - 10 := by omega
    have hM2 : (e + z) % 10 = e + z - 10 := by omega
    rw [hM1, hM2] at hB
    omega
  have hShift : (a + 1) % 10 = a % 10 + 1 := by omega
  rw [hShift]
  omega

theorem ten_three_sixth_terminal_ports
    (a x A e z b w : Nat)
    (ha : a ≤ 18) (hx : x ≤ 1) (hA : A ≤ 1)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hBackA : A = (a + x) / 10)
    (hE : e = a % 10 + (3 + A))
    (hBackE : 1 = (e + z) / 10)
    (hB : b = e % 10 + (e + z) % 10)
    (hBackB : 1 = (b + w) / 10) :
    e = 9 ∧ z = 1 ∧ (a = 6 ∨ a = 15) := by
  exact ten_twelve_sixth_terminal_ports a x A e z b w ha hx hA hz hw hBackA
    (three_to_twelve_emission a A e z b w ha hA hz hw hE hB hBackB)
    hBackE hB hBackB

private theorem three_reverse_zero (x : Nat) (hx : x ≤ 1) :
    (3 + x) / 10 = 0 := by omega

private theorem three_mod_bit (x : Nat) (hx : x ≤ 1) :
    (3 + x) % 10 = 3 + x := by omega

private theorem six_mod_bit (x : Nat) (hx : x ≤ 1) :
    (6 + x) % 10 = 6 + x := by omega

private theorem small_after_six (a x e : Nat) (ha : a ≤ 1) (hx : x ≤ 1)
    (hEmit : e = a % 10 + (6 + x)) : e ≤ 8 := by
  have hMod : a % 10 = a := Nat.mod_eq_of_lt (by omega)
  rw [hMod] at hEmit
  omega

private theorem reverse_one_not_small (e z : Nat) (he : e ≤ 8) (hz : z ≤ 1)
    (hBack : 1 = (e + z) / 10) : False := by omega

theorem physical_ten_three_sixth_terminal_ports
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 3)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    let e := nextColumns g N
    let b := nextColumns e (N + 1)
    carry g (N - 4) = 0 ∧ carry g 5 = 0 ∧
    e 4 = 4 ∧ carry e 4 = 0 ∧ carry b 4 = 0 ∧
    carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1 ∧
    e 5 = 9 ∧ carry e ((N + 1) - 6) = 1 ∧
    (g 5 = 6 ∨ g 5 = 15) := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2N, h3N, h4N, h5N, h3Le, h3ELe, h3E, h4E, h5E⟩ := savedTenTwelve[indices] N hN
  have hGL3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hEL3Bound := carry_bounded e (N + 1) he.2.2.1 3 h3ELe
  have hEB4Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 4) (Nat.sub_le (N + 1) 4)
  have hEB5Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hEB6Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBL3Bound := carry_bounded b (N + 1) hb.2.2.1 3 h3ELe
  have hBB5Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBB6Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hGB4 : carry g (N - 4) = 0 := by
    have h : carry g (N - 4) = (3 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (three_reverse_zero _ hGB5Bound)
  have hGB3 : carry g (N - 3) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceDiv] using
      (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
  have hGL4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3]
    exact savedTenTwelve[ten_low_one] _ hGL3Bound
  have hGL5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hDelay3 : extended g N (N - 3) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG2, hGB3, Nat.reduceMod] using
      folded_delay_update g N 2 h2N hg.2.2.2.1
  have hE3 : e 3 = carry g 3 := by
    simpa only [hG3, hDelay3, savedTenTwelve[ten_mod_bit] _ hGL3Bound, Nat.add_zero] using
      folded_emission_overflow g N 3 h3N hcG
  have hEL4 : carry e 4 = 0 := by
    change (e 3 + carry e 3) / 10 = 0
    exact savedTenTwelve[two_bits_low_zero] _ _ (hE3.symm ▸ hGL3Bound) hEL3Bound
  have hB3 : b 3 ≤ 4 := by
    have h : b 3 = (e 3 + carry e 3) % 10 +
        (e 3 + carry e ((N + 1) - 4)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        folded_emission_no_overflow e (N + 1) 3 h3E he.2.2.2.1 hEFlat
    rw [h]
    exact savedTenTwelve[two_bit_flat_upper] _ _ _ (hE3.symm ▸ hGL3Bound) hEL3Bound hEB4Bound
  have hBL4 : carry b 4 = 0 := by
    change (b 3 + carry b 3) / 10 = 0
    exact savedTenTwelve[four_bit_low_zero] _ _ hB3 hBL3Bound
  have hDelay4 : extended g N (N - 4) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 4 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hEL5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    simp only [hE4, hEL4, Nat.add_zero, Nat.reduceDiv]
  have hB4 : b 4 = 8 + carry e ((N + 1) - 5) := by
    have h : b 4 = 4 % 10 + (4 + carry e ((N + 1) - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4, Nat.add_zero] using
        folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
    exact h.trans (savedTenTwelve[four_flat_value] _ hEB5Bound)
  have hD4Emit : nextColumns b (N + 1) 4 =
      b 4 % 10 + (b 4 + carry b ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL4, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 4 h4E hb.2.2.2.1 hBFlat
  obtain ⟨hEB5, hBB5, _hB4Nine⟩ := four_low_terminal_carries
    (carry e ((N + 1) - 5)) (carry b ((N + 1) - 5))
    (b 4) (nextColumns b (N + 1) 4)
    hEB5Bound hBB5Bound hB4 hD4Emit hD4
  have hDelay5 : extended g N (N - 5) = 3 + carry g (N - 5) := by
    have h : extended g N (N - 5) = (3 + carry g (N - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        folded_delay_update g N 4 h4N hg.2.2.2.1
    exact h.trans (three_mod_bit _ hGB5Bound)
  have hE5Emit : e 5 = g 5 % 10 + (3 + carry g (N - 5)) := by
    simpa only [hGL5, hDelay5, Nat.add_zero] using
      folded_emission_overflow g N 5 h5N hcG
  have hG5Back : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hE5Back : 1 = (e 5 + carry e ((N + 1) - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB5] using
      (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).2
  have hB5Emit : b 5 = e 5 % 10 +
      (e 5 + carry e ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5E he.2.2.2.1 hEFlat
  have hB5Back : 1 = (b 5 + carry b ((N + 1) - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBB5] using
      (folded_carry_transition b (N + 1) 5 h5E hb.2.2.2.1).2
  have hPorts := ten_three_sixth_terminal_ports
    (g 5) (carry g (N - 6)) (carry g (N - 5)) (e 5)
    (carry e ((N + 1) - 6)) (b 5) (carry b ((N + 1) - 6))
    (hg.2.2.1 5 h5N) hGB6Bound hGB5Bound hEB6Bound hBB6Bound
    hG5Back hE5Emit hE5Back hB5Emit hB5Back
  exact ⟨hGB4, hGL5, hE4, hEL4, hBL4, hEB5, hBB5, hPorts⟩

theorem physical_ten_three_small_seventh_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 3)
    (hG5 : g 5 = 6) (hG6 : g 6 ≤ 1)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    False := by
  let e := nextColumns g N
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hN6 : 6 ≤ N := Nat.le_trans (by decide : 6 ≤ 7) hN
  have h5N : 5 < N := Nat.lt_of_lt_of_le (by decide : 5 < 7) hN
  have h6N : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h6E : 6 < N + 1 := Nat.lt_of_lt_of_le h6N (Nat.le_succ N)
  obtain ⟨_hGB4, hGL5, _hE4, _hEL4, _hBL4, _hEB5, _hBB5,
    _hE5, hEB6, _hCases⟩ :=
    physical_ten_three_sixth_terminal_ports g N hg hN6 hG2 hG3 hG4 hcG hcE hcB hD4
  have hGL6 : carry g 6 = 0 := by
    change (g 5 + carry g 5) / 10 = 0
    simp only [hG5, hGL5, Nat.add_zero, Nat.reduceDiv]
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hDelay6 : extended g N (N - 6) = 6 + carry g (N - 6) := by
    have h : extended g N (N - 6) = (6 + carry g (N - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG5] using
        folded_delay_update g N 5 h5N hg.2.2.2.1
    exact h.trans (six_mod_bit _ hGB6Bound)
  have hE6 : e 6 = g 6 % 10 + (6 + carry g (N - 6)) := by
    simpa only [hGL6, hDelay6, Nat.add_zero] using
      folded_emission_overflow g N 6 h6N hcG
  have hE6Small : e 6 ≤ 8 :=
    small_after_six (g 6) (carry g (N - 6)) (e 6) hG6 hGB6Bound hE6
  have hReverse : 1 = (e 6 + carry e ((N + 1) - 7)) / 10 := by
    have hEB6Named : carry e ((N + 1) - 6) = 1 := hEB6
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB6Named] using
      (folded_carry_transition e (N + 1) 6 h6E he.2.2.2.1).2
  exact reverse_one_not_small (e 6) (carry e ((N + 1) - 7)) hE6Small
    (carry_bounded e (N + 1) he.2.2.1 ((N + 1) - 7) (Nat.sub_le (N + 1) 7)) hReverse

#print axioms ten_three_sixth_terminal_ports
#print axioms physical_ten_three_sixth_terminal_ports
#print axioms physical_ten_three_small_seventh_impossible
end P196.Direct196Nongrowth.TerminalTenThreeSixthObstruction
