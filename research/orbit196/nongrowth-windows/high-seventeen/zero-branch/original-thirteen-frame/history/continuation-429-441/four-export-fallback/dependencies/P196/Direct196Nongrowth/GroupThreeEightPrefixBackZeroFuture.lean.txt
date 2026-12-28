import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Actual finite carry identities; no chosen tail or numeric orbit. -/
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem back_high (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hHigh : 10 ≤ q i) :
    backCarry q L i = 1 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have hb := back_bit q L i ha
  have ho := output_bounded q (L - 1 - i)
  change backOutput q L i ≤ 9 at ho
  omega

private theorem back_small (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hSmall : q i ≤ 8) :
    backCarry q L i = 0 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have hb := back_bit q L (i + 1) ha
  omega

private theorem back_nine_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hNine : q i = 9) :
    backCarry q L i = backCarry q L (i + 1) := by
  have hBit := back_bit q L (i + 1) ha
  rw [back_step q L i ha hi, hNine]
  omega

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

private theorem frame_F_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 8 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] = [18, 16, 13, 5, 17, 6, 9, 9])
    (hBack6 : backCarry q L 6 = 0) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7] = [9, 16, 11, 9, 13, 14, 15, 18] := by
  have hp0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hp7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hp0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hp1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hp2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hp3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hp4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hp5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hp6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hp7, hl7]
  have hb6 : backCarry q L 6 = 0 := hBack6
  have hb7 : backCarry q L 7 = 0 :=
    (back_nine_step q L 6 hq (by omega) hp6).symm.trans hb6
  have hb5 : backCarry q L 5 = 0 :=
    back_small q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 0 :=
    back_small q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 1 :=
    back_high q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 1 :=
    back_high q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 1 :=
    back_high q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hNext : Admissible (L + 1) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L hq.1 hClock
    rw [hl1, hp0] at he
    omega
  have hy1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 hq (by omega) (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 0) =
      q 1 + q 0 + carry q 1 + backCarry q L 1 at he
    rw [hp1, hp0, hl2, hb0, hl1, hb1] at he
    omega
  have hy2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 hq (by omega) (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 1) =
      q 2 + q 1 + carry q 2 + backCarry q L 2 at he
    rw [hp2, hp1, hl3, hb1, hl2, hb2] at he
    omega
  have hy3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 hq (by omega) (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 2) =
      q 3 + q 2 + carry q 3 + backCarry q L 3 at he
    rw [hp3, hp2, hl4, hb2, hl3, hb3] at he
    omega
  have hy4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 hq (by omega) (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 3) =
      q 4 + q 3 + carry q 4 + backCarry q L 4 at he
    rw [hp4, hp3, hl5, hb3, hl4, hb4] at he
    omega
  have hy5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 hq (by omega) (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 4) =
      q 5 + q 4 + carry q 5 + backCarry q L 5 at he
    rw [hp5, hp4, hl6, hb4, hl5, hb5] at he
    omega
  have hy6 : nextColumns q L 6 = 15 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hp6, hp5, hl7, hb5, hl6, hb6] at he
    omega
  have hy7 : nextColumns q L 7 = 18 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7]⟩

private theorem frame_A_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 8 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] = [9, 16, 11, 9, 13, 14, 15, 18]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7] = [10, 6, 9, 2, 4, 9, 11, 15] := by
  have hp0 : q 0 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hp7 : q 7 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hp0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hp1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hp2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hp3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hp4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hp5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hp6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hp7, hl7]
  have hb7 : backCarry q L 7 = 1 :=
    back_high q L 7 hq (by omega) (by omega)
  have hb6 : backCarry q L 6 = 1 :=
    back_high q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 :=
    back_high q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 :=
    (back_nine_step q L 3 hq (by omega) hp3).trans hb4
  have hb2 : backCarry q L 2 = 1 :=
    back_high q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 1 :=
    back_high q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 1 :=
    (back_nine_step q L 0 hq (by omega) hp0).trans hb1
  have hClock : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hNext : Admissible (L + 1) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 10 := by
    have he := next_column_overflow_outer q L hq.1 hClock
    rw [hl1, hp0] at he
    omega
  have hy1 : nextColumns q L 1 = 6 := by
    have he := growing_balance q L 1 hq (by omega) (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 0) =
      q 1 + q 0 + carry q 1 + backCarry q L 1 at he
    rw [hp1, hp0, hl2, hb0, hl1, hb1] at he
    omega
  have hy2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 hq (by omega) (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 1) =
      q 2 + q 1 + carry q 2 + backCarry q L 2 at he
    rw [hp2, hp1, hl3, hb1, hl2, hb2] at he
    omega
  have hy3 : nextColumns q L 3 = 2 := by
    have he := growing_balance q L 3 hq (by omega) (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 2) =
      q 3 + q 2 + carry q 3 + backCarry q L 3 at he
    rw [hp3, hp2, hl4, hb2, hl3, hb3] at he
    omega
  have hy4 : nextColumns q L 4 = 4 := by
    have he := growing_balance q L 4 hq (by omega) (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 3) =
      q 4 + q 3 + carry q 4 + backCarry q L 4 at he
    rw [hp4, hp3, hl5, hb3, hl4, hb4] at he
    omega
  have hy5 : nextColumns q L 5 = 9 := by
    have he := growing_balance q L 5 hq (by omega) (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 4) =
      q 5 + q 4 + carry q 5 + backCarry q L 5 at he
    rw [hp5, hp4, hl6, hb4, hl5, hb5] at he
    omega
  have hy6 : nextColumns q L 6 = 11 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hp6, hp5, hl7, hb5, hl6, hb6] at he
    omega
  have hy7 : nextColumns q L 7 = 15 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7]⟩

private theorem frame_E_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 8 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] = [10, 6, 9, 2, 4, 9, 11, 15]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7] = [1, 7, 15, 11, 6, 14, 1, 8] := by
  have hp0 : q 0 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hp7 : q 7 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hp0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hp1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hp2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hp3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hp4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hp5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hp6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hp7, hl7]
  have hb7 : backCarry q L 7 = 1 :=
    back_high q L 7 hq (by omega) (by omega)
  have hb6 : backCarry q L 6 = 1 :=
    back_high q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 :=
    (back_nine_step q L 5 hq (by omega) hp5).trans hb6
  have hb4 : backCarry q L 4 = 0 :=
    back_small q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 0 :=
    back_small q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 0 :=
    (back_nine_step q L 2 hq (by omega) hp2).trans hb3
  have hb1 : backCarry q L 1 = 0 :=
    back_small q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 1 :=
    back_high q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hNext : Admissible (L + 1) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 1 := by
    have he := next_column_overflow_outer q L hq.1 hClock
    rw [hl1, hp0] at he
    omega
  have hy1 : nextColumns q L 1 = 7 := by
    have he := growing_balance q L 1 hq (by omega) (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 0) =
      q 1 + q 0 + carry q 1 + backCarry q L 1 at he
    rw [hp1, hp0, hl2, hb0, hl1, hb1] at he
    omega
  have hy2 : nextColumns q L 2 = 15 := by
    have he := growing_balance q L 2 hq (by omega) (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 1) =
      q 2 + q 1 + carry q 2 + backCarry q L 2 at he
    rw [hp2, hp1, hl3, hb1, hl2, hb2] at he
    omega
  have hy3 : nextColumns q L 3 = 11 := by
    have he := growing_balance q L 3 hq (by omega) (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 2) =
      q 3 + q 2 + carry q 3 + backCarry q L 3 at he
    rw [hp3, hp2, hl4, hb2, hl3, hb3] at he
    omega
  have hy4 : nextColumns q L 4 = 6 := by
    have he := growing_balance q L 4 hq (by omega) (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 3) =
      q 4 + q 3 + carry q 4 + backCarry q L 4 at he
    rw [hp4, hp3, hl5, hb3, hl4, hb4] at he
    omega
  have hy5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 hq (by omega) (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 4) =
      q 5 + q 4 + carry q 5 + backCarry q L 5 at he
    rw [hp5, hp4, hl6, hb4, hl5, hb5] at he
    omega
  have hy6 : nextColumns q L 6 = 1 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hp6, hp5, hl7, hb5, hl6, hb6] at he
    omega
  have hy7 : nextColumns q L 7 = 8 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7]⟩

private theorem frame_D_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 8 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] = [1, 7, 15, 11, 6, 14, 1, 8]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6] = [2, 15, 11, 3, 14, 8, 3] ∧
    16 ≤ nextColumns q L 7 := by
  have hp0 : q 0 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hp7 : q 7 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hp0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hp1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hp2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hp3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hp4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hp5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hp6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hp7, hl7]
  have hb7 : backCarry q L 7 = 0 :=
    back_small q L 7 hq (by omega) (by omega)
  have hb6 : backCarry q L 6 = 0 :=
    back_small q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 :=
    back_high q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 0 :=
    back_small q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 :=
    back_high q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 1 :=
    back_high q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 0 :=
    back_small q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 0 :=
    back_small q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L := by
    unfold nextWidth
    exact if_pos hClock
  have hNext : Admissible (L) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 2 := by
    have he := nongrowing_balance q L 0 hq (by omega) hClock
    change nextColumns q L 0 + 10 * (carry q 1 + backCarry q L 0) =
      2 * q 0 + carry q 0 + backCarry q L 1 at he
    rw [hp0, hl1, hb0, hl0, hb1] at he
    omega
  have hy1 : nextColumns q L 1 = 15 := by
    have he := nongrowing_balance q L 1 hq (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 1) =
      2 * q 1 + carry q 1 + backCarry q L 2 at he
    rw [hp1, hl2, hb1, hl1, hb2] at he
    omega
  have hy2 : nextColumns q L 2 = 11 := by
    have he := nongrowing_balance q L 2 hq (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 2) =
      2 * q 2 + carry q 2 + backCarry q L 3 at he
    rw [hp2, hl3, hb2, hl2, hb3] at he
    omega
  have hy3 : nextColumns q L 3 = 3 := by
    have he := nongrowing_balance q L 3 hq (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 3) =
      2 * q 3 + carry q 3 + backCarry q L 4 at he
    rw [hp3, hl4, hb3, hl3, hb4] at he
    omega
  have hy4 : nextColumns q L 4 = 14 := by
    have he := nongrowing_balance q L 4 hq (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
      2 * q 4 + carry q 4 + backCarry q L 5 at he
    rw [hp4, hl5, hb4, hl4, hb5] at he
    omega
  have hy5 : nextColumns q L 5 = 8 := by
    have he := nongrowing_balance q L 5 hq (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 5) =
      2 * q 5 + carry q 5 + backCarry q L 6 at he
    rw [hp5, hl6, hb5, hl5, hb6] at he
    omega
  have hy6 : nextColumns q L 6 = 3 := by
    have he := nongrowing_balance q L 6 hq (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
      2 * q 6 + carry q 6 + backCarry q L 7 at he
    rw [hp6, hl7, hb6, hl6, hb7] at he
    omega
  have hTail : 16 ≤ nextColumns q L 7 := by
    have he := nongrowing_balance q L 7 hq (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) =
      2 * q 7 + carry q 7 + backCarry q L 8 at he
    rw [hp7, hl8, hb7, hl7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6], hTail⟩

private theorem frame_U_seven
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 8 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [2, 15, 11, 3, 14, 8, 3])
    (hTail : 16 ≤ q 7) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6] = [5, 11, 3, 8, 8, 17, 7] := by
  have hp0 : q 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hp0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hp1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hp2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hp3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hp4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hp5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hp6, hl6]
  have hb7 : backCarry q L 7 = 1 :=
    back_high q L 7 hq (by omega) (by omega)
  have hb6 : backCarry q L 6 = 0 :=
    back_small q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 0 :=
    back_small q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 0 :=
    back_small q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 1 :=
    back_high q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 1 :=
    back_high q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 0 :=
    back_small q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L := by
    unfold nextWidth
    exact if_pos hClock
  have hNext : Admissible (L) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 5 := by
    have he := nongrowing_balance q L 0 hq (by omega) hClock
    change nextColumns q L 0 + 10 * (carry q 1 + backCarry q L 0) =
      2 * q 0 + carry q 0 + backCarry q L 1 at he
    rw [hp0, hl1, hb0, hl0, hb1] at he
    omega
  have hy1 : nextColumns q L 1 = 11 := by
    have he := nongrowing_balance q L 1 hq (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 1) =
      2 * q 1 + carry q 1 + backCarry q L 2 at he
    rw [hp1, hl2, hb1, hl1, hb2] at he
    omega
  have hy2 : nextColumns q L 2 = 3 := by
    have he := nongrowing_balance q L 2 hq (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 2) =
      2 * q 2 + carry q 2 + backCarry q L 3 at he
    rw [hp2, hl3, hb2, hl2, hb3] at he
    omega
  have hy3 : nextColumns q L 3 = 8 := by
    have he := nongrowing_balance q L 3 hq (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 3) =
      2 * q 3 + carry q 3 + backCarry q L 4 at he
    rw [hp3, hl4, hb3, hl3, hb4] at he
    omega
  have hy4 : nextColumns q L 4 = 8 := by
    have he := nongrowing_balance q L 4 hq (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
      2 * q 4 + carry q 4 + backCarry q L 5 at he
    rw [hp4, hl5, hb4, hl4, hb5] at he
    omega
  have hy5 : nextColumns q L 5 = 17 := by
    have he := nongrowing_balance q L 5 hq (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 5) =
      2 * q 5 + carry q 5 + backCarry q L 6 at he
    rw [hp5, hl6, hb5, hl5, hb6] at he
    omega
  have hy6 : nextColumns q L 6 = 7 := by
    have he := nongrowing_balance q L 6 hq (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
      2 * q 6 + carry q 6 + backCarry q L 7 at he
    rw [hp6, hl7, hb6, hl6, hb7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6]⟩

private theorem frame_R_seven
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [5, 11, 3, 8, 8, 17, 7]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5] = [11, 2, 7, 16, 17, 14] := by
  have hp0 : q 0 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hp0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hp1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hp2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hp3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hp4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hp5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hp6, hl6]
  have hb6 : backCarry q L 6 = 0 :=
    back_small q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 :=
    back_high q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 0 :=
    back_small q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 0 :=
    back_small q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 0 :=
    back_small q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 1 :=
    back_high q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 0 :=
    back_small q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L := by
    unfold nextWidth
    exact if_pos hClock
  have hNext : Admissible (L) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 11 := by
    have he := nongrowing_balance q L 0 hq (by omega) hClock
    change nextColumns q L 0 + 10 * (carry q 1 + backCarry q L 0) =
      2 * q 0 + carry q 0 + backCarry q L 1 at he
    rw [hp0, hl1, hb0, hl0, hb1] at he
    omega
  have hy1 : nextColumns q L 1 = 2 := by
    have he := nongrowing_balance q L 1 hq (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 1) =
      2 * q 1 + carry q 1 + backCarry q L 2 at he
    rw [hp1, hl2, hb1, hl1, hb2] at he
    omega
  have hy2 : nextColumns q L 2 = 7 := by
    have he := nongrowing_balance q L 2 hq (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 2) =
      2 * q 2 + carry q 2 + backCarry q L 3 at he
    rw [hp2, hl3, hb2, hl2, hb3] at he
    omega
  have hy3 : nextColumns q L 3 = 16 := by
    have he := nongrowing_balance q L 3 hq (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 3) =
      2 * q 3 + carry q 3 + backCarry q L 4 at he
    rw [hp3, hl4, hb3, hl3, hb4] at he
    omega
  have hy4 : nextColumns q L 4 = 17 := by
    have he := nongrowing_balance q L 4 hq (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
      2 * q 4 + carry q 4 + backCarry q L 5 at he
    rw [hp4, hl5, hb4, hl4, hb5] at he
    omega
  have hy5 : nextColumns q L 5 = 14 := by
    have he := nongrowing_balance q L 5 hq (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 5) =
      2 * q 5 + carry q 5 + backCarry q L 6 at he
    rw [hp5, hl6, hb5, hl5, hb6] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5]⟩

private theorem frame_Q_five
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4] = [11, 2, 7, 16, 17]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4] = [2, 4, 9, 14, 15] := by
  have hp0 : q 0 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hp0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hp1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hp2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hp3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hp4, hl4]
  have hb4 : backCarry q L 4 = 1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 :=
    back_high q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 0 :=
    back_small q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 0 :=
    back_small q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 1 :=
    back_high q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L + 1 := by
    unfold nextWidth
    exact if_neg (by omega)
  have hNext : Admissible (L + 1) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 2 := by
    have he := next_column_overflow_outer q L hq.1 hClock
    rw [hl1, hp0] at he
    omega
  have hy1 : nextColumns q L 1 = 4 := by
    have he := growing_balance q L 1 hq (by omega) (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 0) =
      q 1 + q 0 + carry q 1 + backCarry q L 1 at he
    rw [hp1, hp0, hl2, hb0, hl1, hb1] at he
    omega
  have hy2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 hq (by omega) (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 1) =
      q 2 + q 1 + carry q 2 + backCarry q L 2 at he
    rw [hp2, hp1, hl3, hb1, hl2, hb2] at he
    omega
  have hy3 : nextColumns q L 3 = 14 := by
    have he := growing_balance q L 3 hq (by omega) (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 2) =
      q 3 + q 2 + carry q 3 + backCarry q L 3 at he
    rw [hp3, hp2, hl4, hb2, hl3, hb3] at he
    omega
  have hy4 : nextColumns q L 4 = 15 := by
    have he := growing_balance q L 4 hq (by omega) (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 3) =
      q 4 + q 3 + carry q 4 + backCarry q L 4 at he
    rw [hp4, hp3, hl5, hb3, hl4, hb4] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4]⟩

private theorem frame_S_five
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4] = [2, 4, 9, 14, 15]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3] = [4, 9, 9, 9] ∧
    (11 ≤ nextColumns q L 4 ∧ nextColumns q L 4 ≤ 12) := by
  have hp0 : q 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hp0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hp1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hp2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hp3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hp4, hl4]
  have hb4 : backCarry q L 4 = 1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 :=
    back_high q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 1 :=
    (back_nine_step q L 2 hq (by omega) hp2).trans hb3
  have hb1 : backCarry q L 1 = 0 :=
    back_small q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 0 :=
    back_small q L 0 hq (by omega) (by omega)
  have hClock : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L := by
    unfold nextWidth
    exact if_pos hClock
  have hNext : Admissible (L) (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0 = 4 := by
    have he := nongrowing_balance q L 0 hq (by omega) hClock
    change nextColumns q L 0 + 10 * (carry q 1 + backCarry q L 0) =
      2 * q 0 + carry q 0 + backCarry q L 1 at he
    rw [hp0, hl1, hb0, hl0, hb1] at he
    omega
  have hy1 : nextColumns q L 1 = 9 := by
    have he := nongrowing_balance q L 1 hq (by omega) hClock
    change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 1) =
      2 * q 1 + carry q 1 + backCarry q L 2 at he
    rw [hp1, hl2, hb1, hl1, hb2] at he
    omega
  have hy2 : nextColumns q L 2 = 9 := by
    have he := nongrowing_balance q L 2 hq (by omega) hClock
    change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 2) =
      2 * q 2 + carry q 2 + backCarry q L 3 at he
    rw [hp2, hl3, hb2, hl2, hb3] at he
    omega
  have hy3 : nextColumns q L 3 = 9 := by
    have he := nongrowing_balance q L 3 hq (by omega) hClock
    change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 3) =
      2 * q 3 + carry q 3 + backCarry q L 4 at he
    rw [hp3, hl4, hb3, hl3, hb4] at he
    omega
  have hTail : 11 ≤ nextColumns q L 4 ∧ nextColumns q L 4 ≤ 12 := by
    have he := nongrowing_balance q L 4 hq (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
      2 * q 4 + carry q 4 + backCarry q L 5 at he
    rw [hp4, hl5, hb4, hl4] at he
    have hb5 := back_bit q L 5 hq
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3], hTail⟩

private theorem frame_T_bounded
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5 ≤ L)
    (hp : [q 0,q 1,q 2,q 3]=[4,9,9,9])
    (h4 : 11≤q 4 ∧ q 4≤12) :
    carry q L=0 ∧ nextWidth q L=L ∧ Admissible L (nextColumns q L) ∧
    [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3]=[9,9,9,9] ∧
    nextColumns q L 4≤5 := by
  have hp0 := (List.cons.inj hp).1
  have h1 := (List.cons.inj hp).2
  have hp1 := (List.cons.inj h1).1
  have h2 := (List.cons.inj h1).2
  have hp2 := (List.cons.inj h2).1
  have hp3 := (List.cons.inj (List.cons.inj h2).2).1
  have hl0 : carry q 0=0 := rfl
  have hl1 : carry q 1=0 := by
    change (q 0+carry q 0)/10=0
    rw [hp0,hl0]
  have hl2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hp1,hl1]
  have hl3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hp2,hl2]
  have hl4 : carry q 4=0 := by
    change (q 3+carry q 3)/10=0
    rw [hp3,hl3]
  have hl5 : carry q 5=1 := by
    change (q 4+carry q 4)/10=1
    rw [hl4]
    omega
  have hb4 : backCarry q L 4=1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3=1 :=
    (back_nine_step q L 3 hq (by omega) hp3).trans hb4
  have hb2 : backCarry q L 2=1 :=
    (back_nine_step q L 2 hq (by omega) hp2).trans hb3
  have hb1 : backCarry q L 1=1 :=
    (back_nine_step q L 1 hq (by omega) hp1).trans hb2
  have hb0 : backCarry q L 0=0 :=
    back_small q L 0 hq (by omega) (by omega)
  have hClock : carry q L=0 := by
    simpa only [backCarry,Nat.sub_zero] using hb0
  have hWidth : nextWidth q L=L := by
    unfold nextWidth
    exact if_pos hClock
  have hNext : Admissible L (nextColumns q L) := by
    have he := NormalizationBridge.admissible_next q L hq
    rw [hWidth] at he
    exact he
  have hy0 : nextColumns q L 0=9 := by
    have he := nongrowing_balance q L 0 hq (by omega) hClock
    change nextColumns q L 0+10*(carry q 1+backCarry q L 0)=
      2*q 0+carry q 0+backCarry q L 1 at he
    rw [hp0,hl1,hb0,hl0,hb1] at he
    omega
  have hy1 : nextColumns q L 1=9 := by
    have he := nongrowing_balance q L 1 hq (by omega) hClock
    change nextColumns q L 1+10*(carry q 2+backCarry q L 1)=
      2*q 1+carry q 1+backCarry q L 2 at he
    rw [hp1,hl2,hb1,hl1,hb2] at he
    omega
  have hy2 : nextColumns q L 2=9 := by
    have he := nongrowing_balance q L 2 hq (by omega) hClock
    change nextColumns q L 2+10*(carry q 3+backCarry q L 2)=
      2*q 2+carry q 2+backCarry q L 3 at he
    rw [hp2,hl3,hb2,hl2,hb3] at he
    omega
  have hy3 : nextColumns q L 3=9 := by
    have he := nongrowing_balance q L 3 hq (by omega) hClock
    change nextColumns q L 3+10*(carry q 4+backCarry q L 3)=
      2*q 3+carry q 3+backCarry q L 4 at he
    rw [hp3,hl4,hb3,hl3,hb4] at he
    omega
  have hy4 : nextColumns q L 4≤5 := by
    have he := nongrowing_balance q L 4 hq (by omega) hClock
    change nextColumns q L 4+10*(carry q 5+backCarry q L 4)=
      2*q 4+carry q 4+backCarry q L 5 at he
    rw [hl5,hb4,hl4] at he
    have hb5 := back_bit q L 5 hq
    omega
  exact ⟨hClock,hWidth,hNext,by rw [hy0,hy1,hy2,hy3],hy4⟩

private theorem frame_W_small
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5≤L)
    (hp : [q 0,q 1,q 2,q 3]=[9,9,9,9]) (h4 : q 4≤5) :
    carry q L=0 ∧ nextWidth q L=L := by
  have hp0 := (List.cons.inj hp).1
  have h1 := (List.cons.inj hp).2
  have hp1 := (List.cons.inj h1).1
  have h2 := (List.cons.inj h1).2
  have hp2 := (List.cons.inj h2).1
  have hp3 := (List.cons.inj (List.cons.inj h2).2).1
  have hb4 : backCarry q L 4=0 :=
    back_small q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3=0 :=
    (back_nine_step q L 3 hq (by omega) hp3).trans hb4
  have hb2 : backCarry q L 2=0 :=
    (back_nine_step q L 2 hq (by omega) hp2).trans hb3
  have hb1 : backCarry q L 1=0 :=
    (back_nine_step q L 1 hq (by omega) hp1).trans hb2
  have hb0 : backCarry q L 0=0 :=
    (back_nine_step q L 0 hq (by omega) hp0).trans hb1
  have hClock : carry q L=0 := by
    simpa only [backCarry,Nat.sub_zero] using hb0
  have hWidth : nextWidth q L=L := by
    unfold nextWidth
    exact if_pos hClock
  exact ⟨hClock,hWidth⟩

theorem q_five_prefix_three_nongrowth
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5≤L)
    (hp : [q 0,q 1,q 2,q 3,q 4]=[11,2,7,16,17]) :
    let N := L+1
    let s := nextColumns q L
    let t := nextColumns s N
    let w := nextColumns t N
    carry q L=1 ∧ nextWidth q L=N ∧ Admissible N s ∧
    carry s N=0 ∧ nextWidth s N=N ∧ Admissible N t ∧
    carry t N=0 ∧ nextWidth t N=N ∧ Admissible N w ∧
    carry w N=0 ∧ nextWidth w N=N ∧
    [s 0,s 1,s 2,s 3,s 4]=[2,4,9,14,15] ∧
    [t 0,t 1,t 2,t 3]=[4,9,9,9] ∧ (11≤t 4 ∧ t 4≤12) ∧
    [w 0,w 1,w 2,w 3]=[9,9,9,9] ∧ w 4≤5 := by
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let w := nextColumns t (L+1)
  obtain ⟨hQGrow,hwQ,hS,hSPrefix⟩ := frame_Q_five q L hq hL hp
  obtain ⟨hSNg,hwS,hT,hTPrefix,hT4⟩ :=
    frame_S_five s (L+1) hS (by omega) hSPrefix
  obtain ⟨hTNg,hwT,hW,hWPrefix,hW4⟩ :=
    frame_T_bounded t (L+1) hT (by omega) hTPrefix hT4
  obtain ⟨hWNg,hwW⟩ := frame_W_small w (L+1) hW (by omega) hWPrefix hW4
  exact ⟨hQGrow,hwQ,hS,hSNg,hwS,hT,hTNg,hwT,hW,hWNg,hwW,
    hSPrefix,hTPrefix,hT4,hWPrefix,hW4⟩

theorem q_fourteen_prefix_three_nongrowth
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6≤L)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5]=[11,2,7,16,17,14]) :
    let N := L+1
    let s := nextColumns q L
    let t := nextColumns s N
    let w := nextColumns t N
    carry q L=1 ∧ nextWidth q L=N ∧ Admissible N s ∧
    carry s N=0 ∧ nextWidth s N=N ∧ Admissible N t ∧
    carry t N=0 ∧ nextWidth t N=N ∧ Admissible N w ∧
    carry w N=0 ∧ nextWidth w N=N ∧
    [s 0,s 1,s 2,s 3,s 4]=[2,4,9,14,15] ∧
    [t 0,t 1,t 2,t 3]=[4,9,9,9] ∧ (11≤t 4 ∧ t 4≤12) ∧
    [w 0,w 1,w 2,w 3]=[9,9,9,9] ∧ w 4≤5 ∧ s 5=13 := by
  let s := nextColumns q L
  let t := nextColumns s (L+1)
  let w := nextColumns t (L+1)
  have hFive : [q 0,q 1,q 2,q 3,q 4]=[11,2,7,16,17] := by
    have he := congrArg (fun xs : List Nat => xs.take 5) hp
    exact he
  obtain ⟨hQGrow,hwQ,hS,hSNg,hwS,hT,hTNg,hwT,hW,hWNg,hwW,
    hSPrefix,hTPrefix,hT4,hWPrefix,hW4⟩ :=
    q_five_prefix_three_nongrowth q L hq (by omega) hFive
  have hp0 := (List.cons.inj hp).1
  have hTail1 := (List.cons.inj hp).2
  have hp1 := (List.cons.inj hTail1).1
  have hTail2 := (List.cons.inj hTail1).2
  have hp2 := (List.cons.inj hTail2).1
  have hTail3 := (List.cons.inj hTail2).2
  have hp3 := (List.cons.inj hTail3).1
  have hTail4 := (List.cons.inj hTail3).2
  have hp4 := (List.cons.inj hTail4).1
  have hp5 := (List.cons.inj (List.cons.inj hTail4).2).1
  have hl0 : carry q 0=0 := rfl
  have hl1 : carry q 1=1 := by
    change (q 0+carry q 0)/10=1
    rw [hp0,hl0]
  have hl2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [hp1,hl1]
  have hl3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hp2,hl2]
  have hl4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [hp3,hl3]
  have hl5 : carry q 5=1 := by
    change (q 4+carry q 4)/10=1
    rw [hp4,hl4]
  have hl6 : carry q 6=1 := by
    change (q 5+carry q 5)/10=1
    rw [hp5,hl5]
  have hb4 : backCarry q L 4=1 :=
    back_high q L 4 hq (by omega) (by omega)
  have hb5 : backCarry q L 5=1 :=
    back_high q L 5 hq (by omega) (by omega)
  have hs5 : s 5=13 := by
    have he := growing_balance q L 5 hq (by omega) (by omega) hQGrow
    change s 5+10*(carry q 6+backCarry q L 4)=
      q 5+q 4+carry q 5+backCarry q L 5 at he
    rw [hp5,hp4,hl6,hb4,hl5,hb5] at he
    omega
  exact ⟨hQGrow,hwQ,hS,hSNg,hwS,hT,hTNg,hwT,hW,hWNg,hwW,
    hSPrefix,hTPrefix,hT4,hWPrefix,hW4,hs5⟩

theorem eight_prefix_back_zero_future
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 8≤L)
    (hp : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]=[18,16,13,5,17,6,9,9])
    (hBack6 : backCarry f L 6=0) :
    (iterPairs f L 6).1=L+3 ∧
    Admissible (L+3) (iterPairs f L 6).2 ∧
    [(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,
      (iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5]=[11,2,7,16,17,14] ∧
    (iterPairs f L 7).1=L+4 ∧
    Admissible (L+4) (iterPairs f L 7).2 ∧
    carry (iterPairs f L 7).2 (L+4)=0 ∧
    carry (nextColumns (iterPairs f L 7).2 (L+4)) (L+4)=0 ∧
    carry (nextColumns (nextColumns (iterPairs f L 7).2 (L+4)) (L+4)) (L+4)=0 ∧
    (iterPairs f L 7).2 5=13 := by
  let a := nextColumns f L
  let e := nextColumns a (L+1)
  let d := nextColumns e (L+2)
  let u := nextColumns d (L+3)
  let r := nextColumns u (L+3)
  let q := nextColumns r (L+3)
  let s := nextColumns q (L+3)
  obtain ⟨_hFGrow,hwF,hA,hAPrefix⟩ := frame_F_eight f L hf hL hp hBack6
  obtain ⟨_hAGrow,hwA0,hE,hEPrefix⟩ :=
    frame_A_eight a (L+1) hA (by omega) hAPrefix
  have hwA : nextWidth a (L+1)=L+2 := hwA0
  obtain ⟨_hEGrow,hwE0,hD,hDPrefix⟩ :=
    frame_E_eight e (L+2) hE (by omega) hEPrefix
  have hwE : nextWidth e (L+2)=L+3 := hwE0
  obtain ⟨_hDNg,hwD,hU,hUPrefix,hU7⟩ :=
    frame_D_eight d (L+3) hD (by omega) hDPrefix
  obtain ⟨_hUNg,hwU,hR,hRPrefix⟩ :=
    frame_U_seven u (L+3) hU (by omega) hUPrefix hU7
  obtain ⟨_hRNg,hwR,hQ,hQPrefix⟩ :=
    frame_R_seven r (L+3) hR (by omega) hRPrefix
  obtain ⟨_hQGrow,hwQ0,hS,hSNg,_hwS,_hT,hTNg,_hwT,_hW,hWNg,_hwW,
    _hSPrefix,_hTPrefix,_hT4,_hWPrefix,_hW4,hS5⟩ :=
    q_fourteen_prefix_three_nongrowth q (L+3) hQ (by omega) hQPrefix
  have hwQ : nextWidth q (L+3)=L+4 := hwQ0
  have hSix : iterPairs f L 6=(L+3,q) := by
    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]
  have hSeven : iterPairs f L 7=(L+4,s) := by
    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]
  rw [hSix,hSeven]
  exact ⟨rfl,hQ,hQPrefix,rfl,hS,hSNg,hTNg,hWNg,hS5⟩

#print axioms q_five_prefix_three_nongrowth
#print axioms q_fourteen_prefix_three_nongrowth
#print axioms eight_prefix_back_zero_future
end P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture
