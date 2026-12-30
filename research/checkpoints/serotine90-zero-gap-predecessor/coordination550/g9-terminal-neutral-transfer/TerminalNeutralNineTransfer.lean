import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
A single SAME terminal G/E/B/D neutral-nine transfer. The existing
opposite-nine endpoint is consumed at the original active index.
No recurrence, head shift or earlier-hit assumption is introduced. -/
namespace P196.Direct196Nongrowth.TerminalNeutralNineTransfer

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.GrowingZeroLowNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TerminalNeutralNineState (g : Nat → Nat) (N i : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g i = 0 ∧ carry g (N - i) = 1 ∧
  carry e i = 1 ∧ carry b i = 0

private theorem low_nine_output_inner_one
    (z d : Nat) (hz : z ≤ 1) (hd : d ≤ 9)
    (hEmit : d = 9 + (9 + z) % 10) : z = 1 := by
  omega

theorem physical_terminal_neutral_nine_step
    (g : Nat → Nat) (N i : Nat)
    (hg : Admissible N g) (hPositive : 0 < i) (hi : i < N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hPrevious : g (i - 1) = 9) (hNine : g i = 9)
    (hState : TerminalNeutralNineState g N i)
    (hLow : nextColumns (nextColumns (nextColumns g N) (N + 1))
      (N + 1) i ≤ 9) :
    TerminalNeutralNineState g N i ∧
    (let e := nextColumns g N
     let b := nextColumns e (N + 1)
     e i = 9 ∧ b i = 9 ∧
     carry e (N - i) = 0 ∧ carry b (N - i) = 1 ∧
     TerminalNeutralNineState g N (i + 1)) := by
  have hSaved := hState
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  change carry g i = 0 ∧ carry g (N - i) = 1 ∧
    carry e i = 1 ∧ carry b i = 0 at hState
  obtain ⟨hGL, hGB, hEL, hBL⟩ := hState
  have hiOutput : i < N + 1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hPreviousActive : i - 1 < N := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
  have hPreviousNext : i - 1 + 1 = i := by omega
  have hPreviousIndex : N - 1 - (i - 1) = N - i := by omega
  have hInnerIndex : N - 1 - i = N - (i + 1) := by omega
  have hOutputInnerIndex : N + 1 - (i + 1) = N - i := by omega
  have hDelay : extended g N (N - i) = 0 := by
    simpa only [hPreviousNext, hPreviousIndex, hPrevious, hGB,
      Nat.reduceAdd, Nat.reduceMod] using
      folded_delay_update g N (i - 1) hPreviousActive hg.2.2.2.1
  have hE9 : e i = 9 := by
    simpa only [hNine, hGL, hDelay, Nat.add_zero, Nat.reduceMod] using
      folded_emission_overflow g N i hi hcG
  have hGLNext : carry g (i + 1) = 0 := by
    change (g i + carry g i) / 10 = 0
    rw [hNine, hGL]
  have hGBReverse : 1 = (9 + carry g (N - (i + 1))) / 10 := by
    simpa only [hInnerIndex, hGB, hNine] using
      (folded_carry_transition g N i hi hg.2.2.2.1).2
  have hGBBit := carry_bounded g N hg.2.2.1
    (N - (i + 1)) (Nat.sub_le N (i + 1))
  have hGBNext : carry g (N - (i + 1)) = 1 := by omega
  have hEBNext : carry e (N - i) = 0 := by
    have hDual := growing_zero_low_nine_output_reverse_zero g e N (N + 1) i
      hg he rfl hi hcG (by intro j _hj; rfl) hNine hGLNext hGBNext
    simpa only [hOutputInnerIndex] using hDual
  have hELNext : carry e (i + 1) = 1 := by
    change (e i + carry e i) / 10 = 1
    rw [hE9, hEL]
  have hB9 : b i = 9 := by
    simpa only [Nat.add_sub_cancel, hE9, hEL, hEBNext,
      Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using
      folded_emission_no_overflow e (N + 1) i hiOutput he.2.2.2.1 hEFlat
  have hBLNext : carry b (i + 1) = 0 := by
    change (b i + carry b i) / 10 = 0
    rw [hB9, hBL]
  have hBBBit := carry_bounded b (N + 1) hb.2.2.1 (N - i)
    (Nat.le_trans (Nat.sub_le N i) (Nat.le_succ N))
  have hD : d i = 9 + (9 + carry b (N - i)) % 10 := by
    simpa only [Nat.add_sub_cancel, hB9, hBL, Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow b (N + 1) i hiOutput hb.2.2.2.1 hBFlat
  have hDLow : d i ≤ 9 := hLow
  have hBBNext : carry b (N - i) = 1 :=
    low_nine_output_inner_one (carry b (N - i)) (d i) hBBBit hDLow hD
  have hNext : TerminalNeutralNineState g N (i + 1) :=
    ⟨hGLNext, hGBNext, hELNext, hBLNext⟩
  exact ⟨hSaved, hE9, hB9, hEBNext, hBBNext, hNext⟩

#print axioms physical_terminal_neutral_nine_step
end P196.Direct196Nongrowth.TerminalNeutralNineTransfer
