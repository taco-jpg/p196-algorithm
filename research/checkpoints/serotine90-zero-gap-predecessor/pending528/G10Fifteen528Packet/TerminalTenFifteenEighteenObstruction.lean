import Lean
import P196.Direct196Nongrowth.TerminalTenSixHighObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The SAME terminal rows with G2/G3/G4/G5=9/10/15/18 give E4=7 and E5=15.
A low final column4 instead forces reverseE5=0 and E5<=9 through the
existing public terminal scalar. No actual-orbit or palindrome premise. -/
namespace P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTenSixHighObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedTerminalSix[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.TerminalTenSixHighObstruction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem fifteen_reverse_one (x : Nat) (hx : x ≤ 1) :
    (15 + x) / 10 = 1 := by omega

private theorem eighteen_reverse_one (x : Nat) (hx : x ≤ 1) :
    (18 + x) / 10 = 1 := by omega

theorem physical_ten_fifteen_eighteen_terminal_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 15)
    (hG5 : g 5 = 18)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2N, h3N, h4N, h5N, h3Le, h3ELe, h4BLe, h4E, h5E⟩ := savedTerminalSix[indices] N hN
  have hGL3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hEB5Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBL4Bound := carry_bounded b (N + 1) hb.2.2.1 4 h4BLe
  have hBB5Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hGB4 : carry g (N - 4) = 1 := by
    have h : carry g (N - 4) = (15 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (fifteen_reverse_one _ hGB5Bound)
  have hGB3 : carry g (N - 3) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceDiv] using
      (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
  have hGL4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3]
    exact savedTerminalSix[ten_low_one] _ hGL3Bound
  have hGL5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hDelay3 : extended g N (N - 3) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG2, hGB3, Nat.reduceMod] using
      folded_delay_update g N 2 h2N hg.2.2.2.1
  have hE3 : e 3 = carry g 3 := by
    simpa only [hG3, hDelay3, savedTerminalSix[ten_mod_bit] _ hGL3Bound, Nat.add_zero] using
      folded_emission_overflow g N 3 h3N hcG
  have hEL4 : carry e 4 = 0 := by
    change (e 3 + carry e 3) / 10 = 0
    exact savedTerminalSix[two_bits_low_zero] _ _ (hE3.symm ▸ hGL3Bound)
      (carry_bounded e (N + 1) he.2.2.1 3 h3ELe)
  have hDelay4 : extended g N (N - 4) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 7 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hB4 : b 4 = 14 + carry e ((N + 1) - 5) := by
    have h : b 4 = 7 % 10 + (7 + carry e ((N + 1) - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4, Nat.add_zero] using
        folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
    exact h.trans (savedTerminalSix[seven_flat_value] _ hEB5Bound)
  have hD4Emit : nextColumns b (N + 1) 4 =
      (b 4 + carry b 4) % 10 + (b 4 + carry b ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow b (N + 1) 4 h4E hb.2.2.2.1 hBFlat
  have hEB5 : carry e ((N + 1) - 5) = 0 :=
    ten_six_terminal_low_reverse_zero
      (carry e ((N + 1) - 5)) (carry b 4) (carry b ((N + 1) - 5))
      (b 4) (nextColumns b (N + 1) 4)
      hEB5Bound hBL4Bound hBB5Bound hB4 hD4Emit hD4
  have hE5Upper : e 5 ≤ 9 := by
    apply savedTerminalSix[zero_reverse_upper] (e 5) (carry e ((N + 1) - 6))
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB5] using
      (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).2
  have hGB5 : carry g (N - 5) = 1 := by
    have h : carry g (N - 5) = (18 + carry g (N - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG5] using
        (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
    exact h.trans (eighteen_reverse_one _ hGB6Bound)
  have hDelay5 : extended g N (N - 5) = 6 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4, hGB5, Nat.reduceMod] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hE5 : e 5 = 15 := by
    simpa only [hG5, hGL5, hDelay5, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 5 h5N hcG
  have hBad : (15 : Nat) ≤ 9 := hE5 ▸ hE5Upper
  exact (by decide : ¬ (15 : Nat) ≤ 9) hBad

#print axioms physical_ten_fifteen_eighteen_terminal_impossible
end P196.Direct196Nongrowth.TerminalTenFifteenEighteenObstruction
