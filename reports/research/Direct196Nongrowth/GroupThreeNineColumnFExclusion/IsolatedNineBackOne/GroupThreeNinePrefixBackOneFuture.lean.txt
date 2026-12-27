import P196.Direct196Nongrowth.GroupThreeUNineFuture
import P196.Direct196Nongrowth.GroupThreeShortCarryBridge

/-!
SOURCE_ONLY_UNCOMPILED. The full6 nine-prefix/back-one theorem and its eleven private dependencies are copied literally from frozen GroupThreeShortPrefixFuture b5d98155. No mathematical claim or caller changes. The unused zero10 endpoint and its six private frames remain in the historical source, outside this leaner native dependency closure. Source extraction is not a native admission.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture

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


private theorem frame_one_nine
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [18, 16, 13, 5, 17, 6, 9, 9, 9])
    (hBack6 : backCarry q L 6 = 1) :
    carry q L = 1 ∧
    nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8] = [9, 16, 11, 9, 13, 14, 16, 9, 9] ∧
    carry q 7 = 0 := by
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
  have hp8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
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
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hp8, hl8]
  have hb6 : backCarry q L 6 = 1 := hBack6
  have hb7 : backCarry q L 7 = 1 :=
    (back_nine_step q L 6 hq (by omega) hp6).symm.trans hb6
  have hb8 : backCarry q L 8 = 1 :=
    (back_nine_step q L 7 hq (by omega) hp7).symm.trans hb7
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
  have hy6 : nextColumns q L 6 = 16 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hp6, hp5, hl7, hb5, hl6, hb6] at he
    omega
  have hy7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  have hy8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8], hl7⟩


private theorem frame_a_nine_zero
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [9, 16, 11, 9, 13, 14, 16, 9, 9])
    (hBack7 : backCarry q L 7 = 0) :
    carry q L = 1 ∧
    nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8] = [10, 6, 9, 2, 4, 9, 12, 6, 9] := by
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
  have hp6 : q 6 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hp7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hp8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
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
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hp8, hl8]
  have hb7 : backCarry q L 7 = 0 := hBack7
  have hb8 : backCarry q L 8 = 0 :=
    (back_nine_step q L 7 hq (by omega) hp7).symm.trans hb7
  have hb6 : backCarry q L 6 = 1 := 
    back_high q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 := 
    back_high q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 1 := 
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    have he := back_step q L 3 hq (by omega)
    rw [hp3, hb4] at he
    exact he
  have hb2 : backCarry q L 2 = 1 := 
    back_high q L 2 hq (by omega) (by omega)
  have hb1 : backCarry q L 1 = 1 := 
    back_high q L 1 hq (by omega) (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    have he := back_step q L 0 hq (by omega)
    rw [hp0, hb1] at he
    exact he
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
  have hy6 : nextColumns q L 6 = 12 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hp6, hp5, hl7, hb5, hl6, hb6] at he
    omega
  have hy7 : nextColumns q L 7 = 6 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  have hy8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩


private theorem free_e_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 9 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [10, 6, 9, 2, 4, 9, 12, 6, 9]) :
    carry q L = 1 ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7] = [1, 7, 15, 11, 6, 14, 2, 9] ∧
    nextColumns q L 8 = 15 + backCarry q L 8 := by
  have hq0 : q 0 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hb8Bound := back_bit q L 8 ha
  have hb7 : backCarry q L 7 = 0 := by
    have he := back_step q L 7 ha (by omega)
    rw [hq7] at he
    omega
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 1 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 7 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 15 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 11 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 6 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 2 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 15 + backCarry q L 8 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, hn8⟩
  simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]


private theorem free_d_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 9 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] = [1, 7, 15, 11, 6, 14, 2, 9])
    (h8lo : 15 ≤ q 8) (h8hi : q 8 ≤ 16) :
    carry q L = 0 ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7] = [2, 15, 11, 3, 14, 8, 6, 9] ∧
    (10 ≤ nextColumns q L 8 ∧ nextColumns q L 8 ≤ 13) := by
  have hq0 : q 0 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hl8]
    omega
  have hb9Bound := back_bit q L 9 ha
  have hb8 : backCarry q L 8 = 1 := by
    have he := back_step q L 8 ha (by omega)
    omega
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 0 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 0 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 0 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 2 := by
    have he := nongrowing_balance q L 0 ha (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 15 := by
    have he := nongrowing_balance q L 1 ha (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := nongrowing_balance q L 2 ha (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 3 := by
    have he := nongrowing_balance q L 3 ha (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 14 := by
    have he := nongrowing_balance q L 4 ha (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 8 := by
    have he := nongrowing_balance q L 5 ha (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 6 := by
    have he := nongrowing_balance q L 6 ha (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := nongrowing_balance q L 7 ha (by omega) hGrow
    omega
  have hn8 : 10 ≤ nextColumns q L 8 ∧ nextColumns q L 8 ≤ 13 := by
    have he := nongrowing_balance q L 8 ha (by omega) hGrow
    constructor <;> omega
  refine ⟨hGrow, ?_, hn8⟩
  simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]


theorem nine_prefix_back_one_future
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 9 ≤ L)
    (hp : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] = [18, 16, 13, 5, 17, 6, 9, 9, 9])
    (hFBack6 : backCarry f L 6 = 1) :
    (iterPairs f L 4).1 = L + 3 ∧
    Admissible (L + 3) (iterPairs f L 4).2 ∧
    [(iterPairs f L 4).2 0, (iterPairs f L 4).2 1,
      (iterPairs f L 4).2 2, (iterPairs f L 4).2 3,
      (iterPairs f L 4).2 4, (iterPairs f L 4).2 5,
      (iterPairs f L 4).2 6, (iterPairs f L 4).2 7] =
        [2, 15, 11, 3, 14, 8, 6, 9] ∧
    10 ≤ (iterPairs f L 4).2 8 ∧ (iterPairs f L 4).2 8 ≤ 13 ∧
    (iterPairs f L 6).1 = L + 3 ∧
    Admissible (L + 3) (iterPairs f L 6).2 ∧
    [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1,
      (iterPairs f L 6).2 2, (iterPairs f L 6).2 3,
      (iterPairs f L 6).2 4, (iterPairs f L 6).2 5,
      (iterPairs f L 6).2 6] = [11, 2, 7, 16, 17, 15, 7] ∧
    (iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 6 = 13 := by
  let a := nextColumns f L
  let e := nextColumns a (L + 1)
  let d := nextColumns e (L + 2)
  let u := nextColumns d (L + 3)
  let r := nextColumns u (L + 3)
  let q := nextColumns r (L + 3)
  let s := nextColumns q (L + 3)
  obtain ⟨hFGrow,_hwF,hAdmA,hAPrefix,hLow7⟩ :=
    frame_one_nine f L hf hL hp hFBack6
  have hf0 : f 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hf6 : f 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hABack7 : backCarry a (L + 1) 7 = 0 :=
    GroupThreeShortCarryBridge.growing_nine_zero_low_forces_next_back_zero
      f L hf (by omega) hf0 hf6 hLow7 hFBack6
  obtain ⟨hAGrow,_hwA,hAdmE,hEPrefix9⟩ :=
    frame_a_nine_zero a (L + 1) hAdmA (by omega) hAPrefix hABack7
  obtain ⟨hEGrow,hDPrefix,hD8⟩ :=
    free_e_prefix e (L + 2) hAdmE (by omega) hEPrefix9
  change [d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7] =
    [1,7,15,11,6,14,2,9] at hDPrefix
  change d 8 = 15 + backCarry e (L + 2) 8 at hD8
  have hDRange : 15 ≤ d 8 ∧ d 8 ≤ 16 := by
    have hb := back_bit e (L + 2) 8 hAdmE
    omega
  have hAdmD : Admissible (L + 3) d := by
    have he := NormalizationBridge.admissible_next e (L + 2) hAdmE
    simpa only [nextWidth,hEGrow,Nat.one_ne_zero,if_true,if_false,Nat.add_assoc] using he
  obtain ⟨hDGrow,hUPrefix,hU8⟩ :=
    free_d_prefix d (L + 3) hAdmD (by omega) hDPrefix hDRange.1 hDRange.2
  change [u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7] =
    [2,15,11,3,14,8,6,9] at hUPrefix
  change 10 ≤ u 8 ∧ u 8 ≤ 13 at hU8
  have hAdmU : Admissible (L + 3) u := by
    have he := NormalizationBridge.admissible_next d (L + 3) hAdmD
    simpa only [nextWidth,hDGrow,if_true] using he
  obtain ⟨_hUNg,hwU,_hAdmR,_hRNg,hwR,hAdmQ,_hQGrow,hwQ,hQPrefix,hS6⟩ :=
    GroupThreeUNineFuture.u_eight_prefix_bounded_ninth_forces_thirteen
      u (L + 3) hAdmU (by omega) hUPrefix hU8.1 hU8.2
  change Admissible (L + 3) q at hAdmQ
  change [q 0,q 1,q 2,q 3,q 4,q 5,q 6] =
    [11,2,7,16,17,15,7] at hQPrefix
  change s 6 = 13 at hS6
  have hwF : nextWidth f (L) = L + 1 := by
    simp only [nextWidth, hFGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hwA : nextWidth a (L + 1) = L + 2 := by
    simp only [nextWidth, hAGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hwE : nextWidth e (L + 2) = L + 3 := by
    simp only [nextWidth, hEGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hwD : nextWidth d (L + 3) = L + 3 := by
    simp only [nextWidth, hDGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hSameU : iterPairs f L 4 = (L + 3,u) := by
    simp only [iterPairs,hwF,hwA,hwE,hwD]
  have hSameQ : iterPairs f L 6 = (L + 3,q) := by
    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR]
  have hSameS : iterPairs f L 7 = (L + 4,s) := by
    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameU
  · simpa only [hSameU] using hAdmU
  · simpa only [hSameU] using hUPrefix
  · simpa only [hSameU] using hU8.1
  · simpa only [hSameU] using hU8.2
  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ
  · simpa only [hSameQ] using hAdmQ
  · simpa only [hSameQ] using hQPrefix
  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameS
  · simpa only [hSameS] using hS6


#print axioms nine_prefix_back_one_future
end P196.Direct196Nongrowth.GroupThreeNinePrefixBackOneFuture
