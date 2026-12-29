import P196.Direct196Nongrowth.TerminalNineGlobalFifth
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
Original G3=9,G4=4 and lowD2 force SAME G5=9,E5=14,B5=9.
The accepted opposite-orientation nine-tail theorem supplies reverseE6=0
at original index5. No D4/D5 bound or palindrome premise is used. -/
namespace P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
open P196.Direct196Nongrowth.TerminalNineGlobalFifth
open P196.Direct196Nongrowth.GrowingZeroLowNineTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NineFourSixthPorts (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  g 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry g 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry g 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry g (N - 4) = 0 ∧
  carry e (N - 3) = 1 ∧ carry b (N - 3) = 1 ∧
  carry e (N - 4) = 1 ∧ carry b (N - 4) = 1 ∧
  carry g (N - 5) = 1 ∧ carry g (N - 6) = 1 ∧
  carry e (N - 5) = 0 ∧ carry b (N - 5) = 1

private theorem at_least_six (N : Nat) (hN : 5 ≤ N) (hNot : N ≠ 5) :
    6 ≤ N := by omega

private theorem four_branch_width (g : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 5 ≤ N) (hg0 : g 0 = 10) (hg4 : g 4 = 4) :
    6 ≤ N := by
  apply at_least_six N hN
  intro hFive
  subst N
  have hSym := hg.2.2.2.1 0 hg.1
  have hFalse : (10 : Nat) = 4 := by
    simpa only [Nat.sub_zero, Nat.reduceSub, hg0, hg4] using hSym
  exact (by decide : (10 : Nat) ≠ 4) hFalse

private theorem four_quotient (x : Nat) (hx : x ≤ 1) : (4 + x) / 10 = 0 := by omega
private theorem four_remainder (x : Nat) (hx : x ≤ 1) : (4 + x) % 10 = 4 + x := by omega
private theorem next_indices (N : Nat) (hN : 6 ≤ N) :
    3 < N ∧ 4 < N ∧ 5 < N ∧ 4 < N + 1 ∧ 5 < N + 1 ∧
    N + 1 - 4 = N - 3 ∧ N + 1 - 5 = N - 4 ∧
    N + 1 - 6 = N - 5 := by omega

private theorem fourteen_incoming_ports (b y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 14 % 10 + (14 + y) % 10)
    (hBack : 1 = (b + z) / 10) :
    b = 9 ∧ y = 1 ∧ z = 1 := by omega

private theorem growing_four_upper (a e A : Nat) (hA : A ≤ 1)
    (hE : e = a % 10 + (4 + A)) : e ≤ 14 := by
  have hDigit : a % 10 < 10 := Nat.mod_lt _ (by decide : 0 < 10)
  omega

private theorem fourteen_selected (e b y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUpper : e ≤ 14) (hEBack : 1 = (e + y) / 10)
    (hB : b = (e + 1) % 10 + (e + y) % 10)
    (hBBack : 1 = (b + z) / 10) :
    e = 14 ∧ b = 9 + y := by
  have hLower : 9 ≤ e := by omega
  have hNotNine : e ≠ 9 := by
    intro hNine
    have hYOne : y = 1 := by omega
    have hBZero : b = 0 := by
      simpa only [hNine, hYOne, Nat.reduceAdd, Nat.reduceMod] using hB
    omega
  have hTen : 10 ≤ e := by omega
  have hLinear : b + 20 = 2 * e + 1 + y := by omega
  exact ⟨by omega, by omega⟩

private theorem growing_four_fourteen (a x A : Nat) (ha : a ≤ 18)
    (hx : x ≤ 1) (hA : A ≤ 1)
    (hBack : A = (a + x) / 10)
    (hEmit : 14 = a % 10 + (4 + A)) :
    a = 9 ∧ A = 1 ∧ x = 1 := by
  have hDigit : a % 10 < 10 := Nat.mod_lt _ (by decide : 0 < 10)
  have hAOne : A = 1 := by omega
  have hNine : a = 9 := by omega
  exact ⟨hNine, hAOne, by omega⟩

private theorem nine_reverse_one (z : Nat) (hz : z ≤ 1)
    (h : 1 = (9 + z) / 10) : z = 1 := by omega

/-- Keep the complete SAME-row ordinary-carry result and append the
sixth-column profile. Only the original D2 bound is required. -/
theorem physical_terminal_nine_four_sixth_ports
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9)
    (hg3 : g 3 = 9) (hg4 : g 4 = 4)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    (TerminalFourthMap g N ∧ NineOrdinaryFourth g N) ∧
    6 ≤ N ∧ NineFourSixthPorts g N := by
  have hOld := physical_terminal_nine_ordinary_fourth
    g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2
  have hN6 := four_branch_width g N hg hN hg0 hg4
  obtain ⟨h3N, h4N, h5N, h4Next, h5Next, hNext4, hNext5, hNext6⟩ :=
    next_indices N hN6
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  have hLowG4 : carry g 4 = 1 := hOld.2.1
  have hLowE4 : carry e 4 = 0 := hOld.2.2.1
  have hLowB4 : carry b 4 = 0 := hOld.2.2.2
  have hBackG5Bit : carry g (N - 5) ≤ 1 :=
    carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hBackG4 : carry g (N - 4) = 0 := by
    have hZero := four_quotient (carry g (N - 5)) hBackG5Bit
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg4, hZero] using
      (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
  have hPair : terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (rawD 2, rawD 3) := hOld.1.2
  have hFirst := congrArg (fun p : Nat × Nat => p.1) hPair
  have hD2Raw : rawD 2 ≤ 9 := hD2
  have hMappedLow : (terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3))).1 ≤ 9 := hFirst.symm ▸ hD2Raw
  have hScalarLow : (terminalFourthValues 9 0
      (carry e (N - 3)) (carry b (N - 3))).1 ≤ 9 := by
    simpa only [hg3, hBackG4] using hMappedLow
  obtain ⟨hEBack4, hBBack4⟩ := terminal_nine_zero_reverse_ports
    (carry e (N - 3)) (carry b (N - 3))
    (carry_bounded e (N + 1) he.2.2.1 (N - 3)
      (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N)))
    (carry_bounded b (N + 1) hb.2.2.1 (N - 3)
      (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))) hScalarLow
  have hDelay3 : extended g N (N - 4) = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg3, hBackG4,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 14 := by
    simpa only [hg4, hLowG4, hDelay3, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hB4Emit : b 4 = 14 % 10 + (14 + carry e (N - 4)) % 10 := by
    simpa only [Nat.add_sub_cancel, hE4, hLowE4, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hEFlat
  have hB4Reverse : 1 = (b 4 + carry b (N - 4)) / 10 := by
    simpa only [hNext4, Nat.add_sub_cancel, hBBack4] using
      (folded_carry_transition b (N + 1) 4 h4Next hb.2.2.2.1).2
  obtain ⟨hB4, hEBack5, hBBack5⟩ := fourteen_incoming_ports
    (b 4) (carry e (N - 4)) (carry b (N - 4))
    (carry_bounded e (N + 1) he.2.2.1 (N - 4)
      (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
    (carry_bounded b (N + 1) hb.2.2.1 (N - 4)
      (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N))) hB4Emit hB4Reverse
  have hLowG5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    rw [hg4, hLowG4]
  have hLowE5 : carry e 5 = 1 := by
    change (e 4 + carry e 4) / 10 = 1
    rw [hE4, hLowE4]
  have hLowB5 : carry b 5 = 0 := by
    change (b 4 + carry b 4) / 10 = 0
    rw [hB4, hLowB4]
  have hDelay4 : extended g N (N - 5) = 4 + carry g (N - 5) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg4,
      four_remainder _ hBackG5Bit] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hE5Emit : e 5 = g 5 % 10 + (4 + carry g (N - 5)) := by
    simpa only [hLowG5, Nat.add_zero, hDelay4] using
      folded_emission_overflow g N 5 h5N hcG
  have hE5Upper : e 5 ≤ 14 := growing_four_upper _ _ _ hBackG5Bit hE5Emit
  have hE5Reverse : 1 = (e 5 + carry e (N - 5)) / 10 := by
    simpa only [hNext5, Nat.add_sub_cancel, hEBack5] using
      (folded_carry_transition e (N + 1) 5 h5Next he.2.2.2.1).2
  have hB5Emit : b 5 = (e 5 + 1) % 10 + (e 5 + carry e (N - 5)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE5] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hEFlat
  have hB5Reverse : 1 = (b 5 + carry b (N - 5)) / 10 := by
    simpa only [hNext5, Nat.add_sub_cancel, hBBack5] using
      (folded_carry_transition b (N + 1) 5 h5Next hb.2.2.2.1).2
  have hEBack6Bit : carry e (N - 5) ≤ 1 :=
    carry_bounded e (N + 1) he.2.2.1 (N - 5)
      (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N))
  have hBBack6Bit : carry b (N - 5) ≤ 1 :=
    carry_bounded b (N + 1) hb.2.2.1 (N - 5)
      (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N))
  obtain ⟨hE5, hB5Before⟩ := fourteen_selected (e 5) (b 5)
    (carry e (N - 5)) (carry b (N - 5))
    hEBack6Bit hBBack6Bit hE5Upper hE5Reverse hB5Emit hB5Reverse
  have hG5Reverse : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hEmitFourteen : 14 = g 5 % 10 + (4 + carry g (N - 5)) := by
    simpa only [hE5] using hE5Emit
  obtain ⟨hG5, hBackG5, hBackG6⟩ := growing_four_fourteen
    (g 5) (carry g (N - 6)) (carry g (N - 5))
    (hg.2.2.1 5 h5N)
    (carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6))
    hBackG5Bit hG5Reverse hEmitFourteen
  have hLowG6 : carry g 6 = 0 := by
    change (g 5 + carry g 5) / 10 = 0
    rw [hG5, hLowG5]
  have hReturn := growing_zero_low_nine_output_reverse_zero
    g e N (N + 1) 5 hg he rfl h5N hcG (fun _i _hi => rfl)
    hG5 hLowG6 hBackG6
  have hEBack6 : carry e (N - 5) = 0 := by
    simpa only [Nat.reduceAdd, hNext6] using hReturn
  have hB5 : b 5 = 9 := by
    simpa only [hEBack6, Nat.add_zero] using hB5Before
  have hBReverseNine : 1 = (9 + carry b (N - 5)) / 10 := by
    simpa only [hB5] using hB5Reverse
  have hBBack6 : carry b (N - 5) = 1 :=
    nine_reverse_one _ hBBack6Bit hBReverseNine
  have hLowE6 : carry e 6 = 1 := by
    change (e 5 + carry e 5) / 10 = 1
    rw [hE5, hLowE5]
  have hLowB6 : carry b 6 = 0 := by
    change (b 5 + carry b 5) / 10 = 0
    rw [hB5, hLowB5]
  exact ⟨hOld, hN6, hG5, hE4, hB4, hE5, hB5,
    hLowG5, hLowE5, hLowB5, hLowG6, hLowE6, hLowB6,
    hBackG4, hEBack4, hBBack4, hEBack5, hBBack5,
    hBackG5, hBackG6, hEBack6, hBBack6⟩

#print axioms physical_terminal_nine_four_sixth_ports
end P196.Direct196Nongrowth.TerminalNineFourSixthPorts
