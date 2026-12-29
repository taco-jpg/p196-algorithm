import P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth
import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
New fifth-coordinate restrictions for the SAME terminal100 G3=11 history.
The low D4 premise is explicit in this raw theorem. Its genuine-global
actual consumer derives that premise from the original next-palindrome hit. -/
namespace P196.Direct196Nongrowth.TerminalElevenGlobalFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000ElevenTerminalFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def ElevenGlobalFifthScalars (g e b d x y z w : Nat) : Prop :=
  (g = 0 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨
    g = 9 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14) ∧
  (w = 0 ↔ g = 0 ∨ g = 9) ∧ w ≤ 1 ∧
  (g = 0 → y = 0 ∧ e = 2 ∧ b = 4 ∧ d = 8 + z) ∧
  (g = 9 →
    (x = 0 ∧ e = 1 ∧ b = 2 + y ∧ d = 4 + 2 * y + z) ∨
    (x = 1 ∧ y = 0 ∧ e = 2 ∧ b = 4 ∧ d = 8 + z)) ∧
  ((g = 2 ∨ g = 11) → y = 1 ∧ z = 1 ∧ e = 4 ∧ b = 9 ∧ d = 9) ∧
  ((g = 3 ∨ g = 12) → e = 5 ∧ b = 10 + y ∧ d = 2 * y + z) ∧
  ((g = 4 ∨ g = 13) → e = 6 ∧ b = 12 + y ∧ d = 4 + 2 * y + z) ∧
  ((g = 5 ∨ g = 14) → y = 0 ∧ e = 7 ∧ b = 14 ∧ d = 8 + z)

private theorem coefficient_cases (g : Nat) (hg : g ≤ 18) :
    g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 ∨ g = 16 ∨ g = 17 ∨ g = 18 := by omega

private theorem fifth_scalar_core
    (g e b d x y z w : Nat)
    (hg : g ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = (g + 1) % 10 + (11 + (g + x) / 10) % 10)
    (hReverse : 0 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hW : w = (b + z) / 10)
    (hD : d = b % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    ElevenGlobalFifthScalars g e b d x y z w := by
  rcases coefficient_cases g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit_cases x hx with rfl | rfl
  all_goals rcases bit_cases y hy with rfl | rfl
  all_goals rcases bit_cases z hz with rfl | rfl
  all_goals subst e
  all_goals subst b
  all_goals subst w
  all_goals subst d
  all_goals simp_all [ElevenGlobalFifthScalars]

theorem eleven_global_fifth_scalars
    (g e b d x y z w : Nat)
    (hg : g ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = (g + 1) % 10 + (11 + (g + x) / 10) % 10)
    (hReverse : 0 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hW : w = (b + z) / 10)
    (hD : d = b % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    ElevenGlobalFifthScalars g e b d x y z w := by
  exact fifth_scalar_core g e b d x y z w hg hx hy hz hE hReverse hB hW hD hLow

def ElevenGlobalFifthResult (g d : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry g (N - 3) = 1 ∧ e 3 = 2 ∧
  carry e 4 = 0 ∧ carry b 4 = 0 ∧
  carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 ∧
  e 4 = (g 4 + 1) % 10 + (11 + carry g (N - 4)) % 10 ∧
  0 = (e 4 + carry e (N - 4)) / 10 ∧
  b 4 = e 4 % 10 + (e 4 + carry e (N - 4)) % 10 ∧
  carry b (N - 3) = (b 4 + carry b (N - 4)) / 10 ∧
  d 4 = b 4 % 10 + (b 4 + carry b (N - 4)) % 10 ∧
  ElevenGlobalFifthScalars (g 4) (e 4) (b 4) (d 4)
    (carry g (N - 5)) (carry e (N - 4)) (carry b (N - 4))
    (carry b (N - 3)) ∧
  (d 3 = 8 ↔ g 4 = 0 ∨ g 4 = 9)

private theorem active_columns (N : Nat) (hN : 5 ≤ N) :
    2 < N ∧ 3 < N ∧ 4 < N ∧ 3 < N + 1 ∧ 4 < N + 1 := by omega

private theorem next_sub_four (N : Nat) : N + 1 - 4 = N - 3 := by omega

private theorem eleven_div_bit (x : Nat) (hx : x ≤ 1) :
    (11 + x) / 10 = 1 := by omega

private theorem two_div_bit (x : Nat) (hx : x ≤ 1) :
    (2 + x) / 10 = 0 := by omega

private theorem two_flat_value (x : Nat) (hx : x ≤ 1) :
    (2 + x) % 10 + 2 = 4 + x := by omega

private theorem four_two_bits_div (x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1) :
    (4 + x + y) / 10 = 0 := by omega

private theorem eight_sum_iff (d w : Nat) (h : d = 8 + w) :
    d = 8 ↔ w = 0 := by omega

/-- Retain the whole supplied G11 terminal result. The additional D4 bound
is explicit, and every new fifth carry belongs to the SAME G/E/B/d maps. -/
theorem physical_terminal_eleven_global_fifth
    (g d : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 11)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : ElevenTerminalPorts g d N)
    (hMap4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 = d 4)
    (hD4 : d 4 ≤ 9) :
    ElevenTerminalPorts g d N ∧ ElevenGlobalFifthResult g d N := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2, h3, h4, h3Next, h4Next⟩ := active_columns N hN
  have hEBack4 : carry e (N - 3) = 0 := hOld.2.1
  have hD3 : d 3 = 8 + carry b (N - 3) := hOld.2.2.1
  have hGBack4Bit := carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4)
  have hGBack3 : carry g (N - 3) = 1 := by
    have hEq : carry g (N - 3) = (11 + carry g (N - 4)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hg3] using
        (folded_carry_transition g N 3 h3 hg.2.2.2.1).2
    exact hEq.trans (eleven_div_bit (carry g (N - 4)) hGBack4Bit)
  have hLowG1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hg0]
  have hLowG2 : carry g 2 = 1 := by
    change (g 1 + carry g 1) / 10 = 1
    rw [hg1, hLowG1]
  have hLowG3 : carry g 3 = 1 := by
    change (g 2 + carry g 2) / 10 = 1
    rw [hg2, hLowG2]
  have hLowG4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hg3, hLowG3]
  have hDelay2 : extended g N (N - 3) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg2, hGBack3, Nat.reduceMod] using
      folded_delay_update g N 2 h2 hg.2.2.2.1
  have hE3 : e 3 = 2 := by
    simpa only [hDelay2, hg3, hLowG3, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 3 h3 hcG
  have hELow3Bit := carry_bounded e (N + 1) he.2.2.1 3 (Nat.le_of_lt h3Next)
  have hBLow3Bit := carry_bounded b (N + 1) hb.2.2.1 3 (Nat.le_of_lt h3Next)
  have hELow4 : carry e 4 = 0 := by
    change (e 3 + carry e 3) / 10 = 0
    rw [hE3]
    exact two_div_bit (carry e 3) hELow3Bit
  have hB3 : b 3 = 4 + carry e 3 := by
    have hEq := folded_emission_no_overflow e (N + 1) 3 h3Next he.2.2.2.1 hEFlat
    simpa only [Nat.add_sub_cancel, hEBack4, hE3, Nat.add_zero,
      Nat.reduceMod, two_flat_value (carry e 3) hELow3Bit] using hEq
  have hBLow4 : carry b 4 = 0 := by
    change (b 3 + carry b 3) / 10 = 0
    rw [hB3]
    exact four_two_bits_div (carry e 3) (carry b 3) hELow3Bit hBLow3Bit
  have hGReverse4 : carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 4 h4 hg.2.2.2.1).2
  have hDelay3 : extended g N (N - 4) = (11 + carry g (N - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg3] using
      folded_delay_update g N 3 h3 hg.2.2.2.1
  have hE4 : e 4 = (g 4 + 1) % 10 + (11 + carry g (N - 4)) % 10 := by
    simpa only [hDelay3, hLowG4] using folded_emission_overflow g N 4 h4 hcG
  have hEReverse4 : 0 = (e 4 + carry e (N - 4)) / 10 := by
    simpa only [next_sub_four, Nat.add_sub_cancel, hEBack4] using
      (folded_carry_transition e (N + 1) 4 h4Next he.2.2.2.1).2
  have hB4 : b 4 = e 4 % 10 + (e 4 + carry e (N - 4)) % 10 := by
    simpa only [Nat.add_sub_cancel, hELow4, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hEFlat
  have hBReverse4 : carry b (N - 3) = (b 4 + carry b (N - 4)) / 10 := by
    simpa only [next_sub_four, Nat.add_sub_cancel] using
      (folded_carry_transition b (N + 1) 4 h4Next hb.2.2.2.1).2
  have hDMap : nextColumns b (N + 1) 4 = d 4 := hMap4
  have hD4Eq : d 4 = b 4 % 10 + (b 4 + carry b (N - 4)) % 10 := by
    have hEq : nextColumns b (N + 1) 4 =
        b 4 % 10 + (b 4 + carry b (N - 4)) % 10 := by
      simpa only [Nat.add_sub_cancel, hBLow4, Nat.add_zero] using
        folded_emission_no_overflow b (N + 1) 4 h4Next hb.2.2.2.1 hBFlat
    exact hDMap.symm.trans hEq
  have hEScalar : e 4 =
      (g 4 + 1) % 10 + (11 + (g 4 + carry g (N - 5)) / 10) % 10 := by
    simpa only [hGReverse4] using hE4
  have hScalars := eleven_global_fifth_scalars
    (g 4) (e 4) (b 4) (d 4)
    (carry g (N - 5)) (carry e (N - 4)) (carry b (N - 4))
    (carry b (N - 3)) (hg.2.2.1 4 h4)
    (carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5))
    (carry_bounded e (N + 1) he.2.2.1 (N - 4)
      (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
    (carry_bounded b (N + 1) hb.2.2.1 (N - 4)
      (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
    hEScalar hEReverse4 hB4 hBReverse4 hD4Eq hD4
  have hD3Eight : d 3 = 8 ↔ g 4 = 0 ∨ g 4 = 9 :=
    (eight_sum_iff (d 3) (carry b (N - 3)) hD3).trans hScalars.2.1
  exact ⟨hOld, hLowG4, hGBack3, hE3, hELow4, hBLow4, hGReverse4,
    hE4, hEReverse4, hB4, hBReverse4, hD4Eq, hScalars, hD3Eight⟩

#print axioms eleven_global_fifth_scalars
#print axioms physical_terminal_eleven_global_fifth
end P196.Direct196Nongrowth.TerminalElevenGlobalFifth
