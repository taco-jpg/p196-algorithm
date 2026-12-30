import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED. SAME F7=17,F8=0 gives exact fixed forward prefixes, S7=14 and an affine S8. The existing SAME double guards at7/8 restrict S8 to4/5/6 with correlated reflected carries. Existing private D/U/R/Q helpers are retained byte-for-byte; no new census, tail, guard assumption on another iterate, native call or global P196 assertion.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth
namespace P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard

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

private theorem frame_D_high
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [1, 7, 15, 11, 6, 14, 2])
    (h7 : 5 ≤ q 7 ∧ q 7 ≤ 8) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6] = [2, 15, 11, 3, 14, 8, 5] ∧
    carry q 8 = 0 ∧ nextColumns q L 7 = 2 * q 7 + backCarry q L 8 := by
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
  have hp6 : q 6 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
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
  have hb7 : backCarry q L 7 = 0 := back_small q L 7 hq (by omega) (by omega)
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
  have hy6 : nextColumns q L 6 = 5 := by
    have he := nongrowing_balance q L 6 hq (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
      2 * q 6 + carry q 6 + backCarry q L 7 at he
    rw [hp6, hl7, hb6, hl6, hb7] at he
    omega
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hl7]
    omega
  have hTail7 : nextColumns q L 7 = 2 * q 7 + backCarry q L 8 := by
    have he := nongrowing_balance q L 7 hq (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) =
      2 * q 7 + carry q 7 + backCarry q L 8 at he
    rw [hl8,hb7,hl7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6], hl8, hTail7⟩


private theorem frame_U_five
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [2, 15, 11, 3, 14, 8, 5]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5] = [5, 11, 3, 8, 8, 17] ∧
    nextColumns q L 6 = 10 + backCarry q L 7 ∧ carry q 7 = 0 := by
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
  have hp6 : q 6 = 5 := by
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
  have hTail : nextColumns q L 6 = 10 + backCarry q L 7 := by
    have he := nongrowing_balance q L 6 hq (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
      2 * q 6 + carry q 6 + backCarry q L 7 at he
    rw [hl7, hb6, hp6, hl6] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5], hTail, hl7⟩


private theorem frame_R_ten_eleven
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5] = [5, 11, 3, 8, 8, 17])
    (h6 : 10 ≤ q 6 ∧ q 6 ≤ 11) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5] = [11, 2, 7, 16, 17, 15] ∧
    nextColumns q L 6 + 19 = 2 * q 6 + backCarry q L 7 ∧ carry q 7 = 1 := by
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
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hl6]
    omega
  have hb6 : backCarry q L 6 = 1 :=
    back_high q L 6 hq (by omega) (by omega)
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
  have hy5 : nextColumns q L 5 = 15 := by
    have he := nongrowing_balance q L 5 hq (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 5) =
      2 * q 5 + carry q 5 + backCarry q L 6 at he
    rw [hp5, hl6, hb5, hl5, hb6] at he
    omega
  have hTail : nextColumns q L 6 + 19 = 2 * q 6 + backCarry q L 7 := by
    have he := nongrowing_balance q L 6 hq (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
      2 * q 6 + carry q 6 + backCarry q L 7 at he
    rw [hl7, hb6, hl6] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5], hTail, hl7⟩


private theorem frame_Q_one_four
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5] = [11, 2, 7, 16, 17, 15])
    (h6 : 1 ≤ q 6 ∧ q 6 ≤ 4) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5] = [2, 4, 9, 14, 15, 14] ∧
    nextColumns q L 6 = q 6 + 6 ∧
    carry (nextColumns q L) 6 = 1 ∧ carry q 7 = 0 := by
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
  have hp5 : q 5 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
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
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hp5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hl6]
    omega
  have hb6 : backCarry q L 6 = 0 :=
    back_small q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 :=
    back_high q L 5 hq (by omega) (by omega)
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
  have hy5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 hq (by omega) (by omega) hClock
    change nextColumns q L 5 + 10 * (carry q 6 + backCarry q L 4) =
      q 5 + q 4 + carry q 5 + backCarry q L 5 at he
    rw [hp5, hp4, hl6, hb4, hl5, hb5] at he
    omega
  have hSix : nextColumns q L 6 = q 6 + 6 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hl7, hb5, hp5, hl6, hb6] at he
    omega
  have hLow : carry (nextColumns q L) 6 = 1 := by
    have hb := carry_bounded (nextColumns q L) (L+1) hNext.2.2.1 5 (by omega)
    change (nextColumns q L 5 + carry (nextColumns q L) 5) / 10 = 1
    rw [hy5]
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5], hSix, hLow, hl7⟩


private theorem frame_F_seventeen_zero
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [18, 16, 13, 5, 17, 6, 9, 17, 0]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8] = [9, 16, 11, 9, 13, 14, 16, 7, 8] := by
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
  have hp7 : q 7 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hp8 : q 8 = 0 := by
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
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hp7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hp8, hl8]
  have hb8 : backCarry q L 8 = 0 :=
    back_small q L 8 hq (by omega) (by omega)
  have hb7 : backCarry q L 7 = 1 :=
    back_high q L 7 hq (by omega) (by omega)
  have hb6 : backCarry q L 6 = 1 :=
    (back_nine_step q L 6 hq (by omega) hp6).trans hb7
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
  have hy7 : nextColumns q L 7 = 7 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  have hy8 : nextColumns q L 8 = 8 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩

private theorem frame_A_seven_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [9, 16, 11, 9, 13, 14, 16, 7, 8]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8] = [10, 6, 9, 2, 4, 9, 12, 14, 15] := by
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
  have hp7 : q 7 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hp8 : q 8 = 8 := by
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
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hp7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hp8, hl8]
  have hb8 : backCarry q L 8 = 0 :=
    back_small q L 8 hq (by omega) (by omega)
  have hb7 : backCarry q L 7 = 0 :=
    back_small q L 7 hq (by omega) (by omega)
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
  have hy6 : nextColumns q L 6 = 12 := by
    have he := growing_balance q L 6 hq (by omega) (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 5) =
      q 6 + q 5 + carry q 6 + backCarry q L 6 at he
    rw [hp6, hp5, hl7, hb5, hl6, hb6] at he
    omega
  have hy7 : nextColumns q L 7 = 14 := by
    have he := growing_balance q L 7 hq (by omega) (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 6) =
      q 7 + q 6 + carry q 7 + backCarry q L 7 at he
    rw [hp7, hp6, hl8, hb6, hl7, hb7] at he
    omega
  have hy8 : nextColumns q L 8 = 15 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩

private theorem frame_E_fourteen_fifteen
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [10, 6, 9, 2, 4, 9, 12, 14, 15]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8] = [1, 7, 15, 11, 6, 14, 2, 8, 11] := by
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
  have hp6 : q 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hp7 : q 7 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hp8 : q 8 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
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
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hp8, hl8]
  have hb8 : backCarry q L 8 = 1 :=
    back_high q L 8 hq (by omega) (by omega)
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
  have hy6 : nextColumns q L 6 = 2 := by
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
  have hy8 : nextColumns q L 8 = 11 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩

theorem high_seventeen_zero_forward_guard_profiles
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 9≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) :
    let N := L+3
    let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs f L 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    d 7=8 ∧ d 8=11 ∧ u 7=17 ∧ r 7=14 ∧ q 7=9 ∧
    s 7=14 ∧ carry s 7=1 ∧ carry s 8=1 ∧
    s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 7)
      (carry s 7+carry s (N+1-1-7))
      (carry v 7+carry v (N+1-1-7)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
      (carry s 8+carry s (N+1-1-8))
      (carry v 8+carry v (N+1-1-8)) →
     ((backCarry d N 9=0 ∧ backCarry u N 9=1 ∧ backCarry r N 9=1 ∧ s 8=4) ∨
      (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ s 8=5) ∨
      (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=1 ∧ s 8=6))) := by
  let N := L+3
  let a := nextColumns f L
  let e := nextColumns a (L+1)
  let d := nextColumns e (L+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change iterPairs f L 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    d 7=8 ∧ d 8=11 ∧ u 7=17 ∧ r 7=14 ∧ q 7=9 ∧
    s 7=14 ∧ carry s 7=1 ∧ carry s 8=1 ∧
    s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 7)
      (carry s 7+carry s (N+1-1-7))
      (carry v 7+carry v (N+1-1-7)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
      (carry s 8+carry s (N+1-1-8))
      (carry v 8+carry v (N+1-1-8)) →
     ((backCarry d N 9=0 ∧ backCarry u N 9=1 ∧ backCarry r N 9=1 ∧ s 8=4) ∨
      (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=0 ∧ s 8=5) ∨
      (backCarry d N 9=1 ∧ backCarry u N 9=0 ∧ backCarry r N 9=1 ∧ s 8=6)))
  have hF0Value : f 0=18 := by
    exact congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
  have hF1Value : f 1=16 := by
    exact congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
  have hF2Value : f 2=13 := by
    exact congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
  have hF3Value : f 3=5 := by
    exact congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
  have hF4Value : f 4=17 := by
    exact congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
  have hF5Value : f 5=6 := by
    exact congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
  have hF6Value : f 6=9 := by
    exact congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
  have hFPrefix9 : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8]=
      [18,16,13,5,17,6,9,17,0] := by
    rw [hF0Value,hF1Value,hF2Value,hF3Value,hF4Value,hF5Value,hF6Value,hF7,hF8]
  obtain ⟨hFG,hwF,hA,hAPrefix9⟩ :=
    frame_F_seventeen_zero f L hf hRoom hFPrefix9
  obtain ⟨hAG,hwA,hE,hEPrefix9⟩ :=
    frame_A_seven_eight a (L+1) hA (by omega) hAPrefix9
  obtain ⟨hEG,hwE,hD,hDPrefix9⟩ :=
    frame_E_fourteen_fifteen e (L+2) hE (by omega) hEPrefix9
  have hD7 : d 7=8 := by
    exact congrArg (fun xs : List Nat => xs[7]?.getD 0) hDPrefix9
  have hD8 : d 8=11 := by
    exact congrArg (fun xs : List Nat => xs[8]?.getD 0) hDPrefix9
  have hDPrefix : [d 0,d 1,d 2,d 3,d 4,d 5,d 6]=[1,7,15,11,6,14,2] := by
    exact congrArg (fun xs : List Nat => xs.take 7) hDPrefix9
  obtain ⟨hDNg,hwD,hU,hUPrefix,hDLow8,hU7Raw⟩ :=
    frame_D_high d N hD (by dsimp [N]; omega) hDPrefix (by omega)
  change u 7=2*d 7+backCarry d N 8 at hU7Raw
  have hDBack8 : backCarry d N 8=1 :=
    back_high d N 8 hD (by dsimp [N]; omega) (by omega)
  have hU7 : u 7=17 := by omega
  have hDLow9 : carry d 9=1 := by
    change (d 8+carry d 8)/10=1
    rw [hD8,hDLow8]
  have hDBit9 := back_bit d N 9 hD
  have hUBit9 := back_bit u N 9 hU
  have hU8Eq := nongrowing_balance d N 8 hD (by dsimp [N]; omega) hDNg
  change u 8+10*(carry d 9+backCarry d N 8)=
    2*d 8+carry d 8+backCarry d N 9 at hU8Eq
  have hU8 : u 8=2+backCarry d N 9 := by omega
  obtain ⟨hUNg,hwU,hR,hRPrefix,hR6Raw,hULow7⟩ :=
    frame_U_five u N hU (by dsimp [N]; omega) hUPrefix
  change r 6=10+backCarry u N 7 at hR6Raw
  have hUBack7 : backCarry u N 7=1 :=
    back_high u N 7 hU (by dsimp [N]; omega) (by omega)
  have hUBack8 : backCarry u N 8=0 :=
    back_small u N 8 hU (by dsimp [N]; omega) (by omega)
  have hR6 : r 6=11 := by omega
  obtain ⟨hRNg,hwR,hQ,hQPrefix,hQ6Raw,hRLow7⟩ :=
    frame_R_ten_eleven r N hR (by dsimp [N]; omega) hRPrefix (by omega)
  change q 6+19=2*r 6+backCarry r N 7 at hQ6Raw
  have hULow8 : carry u 8=1 := by
    change (u 7+carry u 7)/10=1
    rw [hU7,hULow7]
  have hULow9 : carry u 9=0 := by
    change (u 8+carry u 8)/10=0
    rw [hULow8]
    omega
  have hR7Eq := nongrowing_balance u N 7 hU (by dsimp [N]; omega) hUNg
  change r 7+10*(carry u 8+backCarry u N 7)=
    2*u 7+carry u 7+backCarry u N 8 at hR7Eq
  have hR7 : r 7=14 := by omega
  have hR8Eq := nongrowing_balance u N 8 hU (by dsimp [N]; omega) hUNg
  change r 8+10*(carry u 9+backCarry u N 8)=
    2*u 8+carry u 8+backCarry u N 9 at hR8Eq
  have hR8 : r 8=5+2*backCarry d N 9+backCarry u N 9 := by omega
  have hRBack7 : backCarry r N 7=1 :=
    back_high r N 7 hR (by dsimp [N]; omega) (by omega)
  have hRBack8 : backCarry r N 8=0 :=
    back_small r N 8 hR (by dsimp [N]; omega) (by omega)
  have hRBit9 := back_bit r N 9 hR
  have hRLow8 : carry r 8=1 := by
    change (r 7+carry r 7)/10=1
    rw [hR7,hRLow7]
  have hRLow9 : carry r 9=0 := by
    change (r 8+carry r 8)/10=0
    rw [hRLow8]
    omega
  have hQ6 : q 6=4 := by omega
  obtain ⟨hQG,hwQ,hS,hSPrefix,hS6Raw,hSLow6,hQLow7⟩ :=
    frame_Q_one_four q N hQ (by dsimp [N]; omega) hQPrefix (by omega)
  change s 6=q 6+6 at hS6Raw
  change carry s 6=1 at hSLow6
  have hS6 : s 6=10 := by omega
  have hQ7Eq := nongrowing_balance r N 7 hR (by dsimp [N]; omega) hRNg
  change q 7+10*(carry r 8+backCarry r N 7)=
    2*r 7+carry r 7+backCarry r N 8 at hQ7Eq
  have hQ7 : q 7=9 := by omega
  have hQ8Eq := nongrowing_balance r N 8 hR (by dsimp [N]; omega) hRNg
  change q 8+10*(carry r 9+backCarry r N 8)=
    2*r 8+carry r 8+backCarry r N 9 at hQ8Eq
  have hQ8 : q 8=11+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 := by omega
  have hQBack8 : backCarry q N 8=1 :=
    back_high q N 8 hQ (by dsimp [N]; omega) (by omega)
  have hQBack7 : backCarry q N 7=1 :=
    (back_nine_step q N 7 hQ (by dsimp [N]; omega) hQ7).trans hQBack8
  have hQBack6 : backCarry q N 6=0 :=
    back_small q N 6 hQ (by dsimp [N]; omega) (by omega)
  have hQLow8 : carry q 8=0 := by
    change (q 7+carry q 7)/10=0
    rw [hQ7,hQLow7]
  have hQLow9 : carry q 9=1 := by
    change (q 8+carry q 8)/10=1
    rw [hQLow8]
    omega
  have hS7Eq := growing_balance q N 7 hQ (by omega) (by dsimp [N]; omega) hQG
  change s 7+10*(carry q 8+backCarry q N 6)=
    q 7+q 6+carry q 7+backCarry q N 7 at hS7Eq
  have hS7 : s 7=14 := by omega
  have hS8Eq := growing_balance q N 8 hQ (by omega) (by dsimp [N]; omega) hQG
  change s 8+10*(carry q 9+backCarry q N 7)=
    q 8+q 7+carry q 8+backCarry q N 8 at hS8Eq
  have hS8 : s 8=1+4*backCarry d N 9+2*backCarry u N 9+backCarry r N 9 := by omega
  have hSLow7 : carry s 7=1 := by
    change (s 6+carry s 6)/10=1
    rw [hS6,hSLow6]
  have hSLow8 : carry s 8=1 := by
    change (s 7+carry s 7)/10=1
    rw [hS7,hSLow7]
  have hSLow9 : carry s 9=0 := by
    change (s 8+carry s 8)/10=0
    rw [hSLow8]
    omega
  have hSBack6 : backCarry s (N+1) 6=1 :=
    back_high s (N+1) 6 hS (by dsimp [N]; omega) (by omega)
  have hSBack7 : backCarry s (N+1) 7=1 :=
    back_high s (N+1) 7 hS (by dsimp [N]; omega) (by omega)
  have hSBack8 : backCarry s (N+1) 8=0 :=
    back_small s (N+1) 8 hS (by dsimp [N]; omega) (by omega)
  have hQPrefix5 : [q 0,q 1,q 2,q 3,q 4]=[11,2,7,16,17] := by
    exact congrArg (fun xs : List Nat => xs.take 5) hQPrefix
  obtain ⟨_hQG2,_hwQ2,_hS2,hSNg,_hwS,hV,hVNg,_hwV,_hW,hWNg,_hwW,
    _hSPrefix2,_hVPrefix,_hV4,_hWPrefix,_hW4⟩ :=
    GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth
      q N hQ (by dsimp [N]; omega) hQPrefix5
  have hSeven : iterPairs f L 7=(N+1,s) := by
    simp only [iterPairs,hwF,hwA,hwE,hwD,hwU,hwR,hwQ]
  rw [hSeven]
  refine ⟨rfl,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,?_⟩
  intro hGuard7 hGuard8
  have hV6Eq := nongrowing_balance s (N+1) 6 hS (by dsimp [N]; omega) hSNg
  change v 6+10*(carry s 7+backCarry s (N+1) 6)=
    2*s 6+carry s 6+backCarry s (N+1) 7 at hV6Eq
  have hV6 : v 6=2 := by omega
  have hVLow6 := carry_bounded v (N+1) hV.2.2.1 6 (by dsimp [N]; omega)
  have hVLow7 : carry v 7=0 := by
    change (v 6+carry v 6)/10=0
    rw [hV6]
    omega
  have hV7Eq := nongrowing_balance s (N+1) 7 hS (by dsimp [N]; omega) hSNg
  change v 7+10*(carry s 8+backCarry s (N+1) 7)=
    2*s 7+carry s 7+backCarry s (N+1) 8 at hV7Eq
  have hV7 : v 7=9 := by omega
  have hVLow8 : carry v 8=0 := by
    change (v 7+carry v 7)/10=0
    rw [hV7,hVLow7]
  have hIndex7 : N+1-1-7=N+1-8 := by omega
  have hIndex8 : N+1-1-8=N+1-9 := by omega
  rw [hIndex7] at hGuard7
  rw [hIndex8] at hGuard8
  change _root_.Direct196Nongrowth.DoubleLowGuard (s 7)
    (carry s 7+backCarry s (N+1) 8)
    (carry v 7+backCarry v (N+1) 8) at hGuard7
  change _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
    (carry s 8+backCarry s (N+1) 9)
    (carry v 8+backCarry v (N+1) 9) at hGuard8
  have hVBit8 := back_bit v (N+1) 8 hV
  have hVBit9 := back_bit v (N+1) 9 hV
  have hSBit9 := back_bit s (N+1) 9 hS
  have hVBack8 : backCarry v (N+1) 8=1 := by
    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard7
    omega
  have hVBackEq := back_column_equation v (N+1) 8 hV.2.2.2.1 (by dsimp [N]; omega)
  change backOutput v (N+1) 8+10*backCarry v (N+1) 8=
    v 8+backCarry v (N+1) 9 at hVBackEq
  have hV8Eq := nongrowing_balance s (N+1) 8 hS (by dsimp [N]; omega) hSNg
  change v 8+10*(carry s 9+backCarry s (N+1) 8)=
    2*s 8+carry s 8+backCarry s (N+1) 9 at hV8Eq
  have hS8Lower : 4≤s 8 := by omega
  have hS8Cases : s 8=4 ∨ s 8=5 ∨ s 8=6 := by
    unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuard8
    omega
  rcases hS8Cases with hFour | hFive | hSix
  · exact Or.inl ⟨by omega,by omega,by omega,hFour⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,hFive⟩)
  · exact Or.inr (Or.inr ⟨by omega,by omega,by omega,hSix⟩)


private theorem zero_forward_growth_output (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hGrow : carry q L=1) :
    nextColumns q L i+10*backCarry q L (i-1)=
      output q i+q (i-1)+backCarry q L i := by
  have hg := growing_balance q L i ha hi0 hi hGrow
  have hl := column_equation q i
  omega

private theorem zero_forward_low_bounds (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem zero_forward_back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

/-- Small scalar obligations for exposing existing common future ports. -/
private theorem common_ports_room (L : Nat) (hRoom : 12≤L) :
    9<L+4 ∧ 10<L+4 := by
  omega

private theorem common_ports_eleven_low (c : Nat) (hc : c≤1) :
    (11+c)/10=1 := by
  omega

theorem high_seventeen_double_zero_common_future_ports
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 12≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) :
    let N := L+3
    let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs f L 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 7)
      (carry s 7+carry s (N+1-1-7))
      (carry v 7+carry v (N+1-1-7)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
      (carry s 8+carry s (N+1-1-8))
      (carry v 8+carry v (N+1-1-8)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 10)
      (carry s 10+carry s (N+1-1-10))
      (carry v 10+carry v (N+1-1-10)) →
     (f 10=9 ∨ f 10=18) ∧ d 10=9 ∧ d 11≤1 ∧ s 9=15 ∧ s 10=16 ∧
     q 10=17 ∧
     carry d 11=1 ∧ carry u 11=0 ∧ carry r 11=1 ∧ carry q 11=1 ∧
     carry s 11=1 ∧ carry s 10=1 ∧ carry v 10=1 ∧
     backCarry u N 11=0 ∧ backCarry r N 11=0) := by
  let N := L+3
  let a := nextColumns f L
  let e := nextColumns a (L+1)
  let d := nextColumns e (L+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change iterPairs f L 7=(N+1,s) ∧ Admissible (N+1) s ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 ∧
    (_root_.Direct196Nongrowth.DoubleLowGuard (s 7)
      (carry s 7+carry s (N+1-1-7))
      (carry v 7+carry v (N+1-1-7)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 8)
      (carry s 8+carry s (N+1-1-8))
      (carry v 8+carry v (N+1-1-8)) →
     _root_.Direct196Nongrowth.DoubleLowGuard (s 10)
      (carry s 10+carry s (N+1-1-10))
      (carry v 10+carry v (N+1-1-10)) →
     (f 10=9 ∨ f 10=18) ∧ d 10=9 ∧ d 11≤1 ∧ s 9=15 ∧ s 10=16 ∧
     q 10=17 ∧
     carry d 11=1 ∧ carry u 11=0 ∧ carry r 11=1 ∧ carry q 11=1 ∧
     carry s 11=1 ∧ carry s 10=1 ∧ carry v 10=1 ∧
     backCarry u N 11=0 ∧ backCarry r N 11=0)
  have hParent := high_seventeen_zero_forward_guard_profiles
    f L hf (by omega) hPrefix hF7 hF8
  rcases hParent with
    ⟨hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hRestrict⟩
  refine ⟨hSame,hS,hSNg,hVNg,hWNg,?_⟩
  intro hGuard7 hGuard8 hGuard10
  have hPorts := hRestrict hGuard7 hGuard8
  have hF0Value : f 0=18 := by
    exact congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
  have hF1Value : f 1=16 := by
    exact congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
  have hF2Value : f 2=13 := by
    exact congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
  have hF3Value : f 3=5 := by
    exact congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
  have hF4Value : f 4=17 := by
    exact congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
  have hF5Value : f 5=6 := by
    exact congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
  have hF6Value : f 6=9 := by
    exact congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
  have hFPrefix9 : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8]=
      [18,16,13,5,17,6,9,17,0] := by
    rw [hF0Value,hF1Value,hF2Value,hF3Value,hF4Value,hF5Value,hF6Value,hF7,hF8]
  obtain ⟨hFG,hwF,hA,hAPrefix9⟩ :=
    frame_F_seventeen_zero f L hf (by omega) hFPrefix9
  obtain ⟨hAG,hwA,hE,hEPrefix9⟩ :=
    frame_A_seven_eight a (L+1) hA (by omega) hAPrefix9
  obtain ⟨hEG,hwE,hD,hDPrefix9⟩ :=
    frame_E_fourteen_fifteen e (L+2) hE (by omega) hEPrefix9
  have hA8 : a 8=8 := by
    exact congrArg (fun xs : List Nat => xs[8]?.getD 0) hAPrefix9
  have hE8 : e 8=15 := by
    exact congrArg (fun xs : List Nat => xs[8]?.getD 0) hEPrefix9
  have hDPrefix : [d 0,d 1,d 2,d 3,d 4,d 5,d 6]=[1,7,15,11,6,14,2] := by
    exact congrArg (fun xs : List Nat => xs.take 7) hDPrefix9
  obtain ⟨hDNg,hwD,hU,hUPrefix,hDLow8,_hU7Raw⟩ :=
    frame_D_high d N hD (by dsimp [N]; omega) hDPrefix (by omega)
  obtain ⟨hUNg,hwU,hR,hRPrefix,hR6Raw,hULow7⟩ :=
    frame_U_five u N hU (by dsimp [N]; omega) hUPrefix
  change r 6=10+backCarry u N 7 at hR6Raw
  have hUBack7 : backCarry u N 7=1 :=
    back_high u N 7 hU (by dsimp [N]; omega) (by omega)
  have hR6 : r 6=11 := by omega
  obtain ⟨hRNg,hwR,hQ,hQPrefix,hQ6Raw,hRLow7⟩ :=
    frame_R_ten_eleven r N hR (by dsimp [N]; omega) hRPrefix (by omega)
  change q 6+19=2*r 6+backCarry r N 7 at hQ6Raw
  have hRBack7 : backCarry r N 7=1 :=
    back_high r N 7 hR (by dsimp [N]; omega) (by omega)
  have hQ6 : q 6=4 := by omega
  obtain ⟨hQG,hwQ,_hS,_hSPrefix,_hS6,_hSLow6,hQLow7⟩ :=
    frame_Q_one_four q N hQ (by dsimp [N]; omega) hQPrefix (by omega)
  have hFBit8 := carry_bounded f L hf.2.2.1 8 (by omega)
  have hFLow9 : carry f 9=0 := by
    change (f 8+carry f 8)/10=0
    rw [hF8]
    omega
  have hFLow10 : carry f 10=0 := by
    change (f 9+carry f 9)/10=0
    rw [hF9,hFLow9]
  have hFOut9 := column_equation f 9
  change output f 9+10*carry f 10=f 9+carry f 9 at hFOut9
  have hFBack8 : backCarry f L 8=0 := back_small f L 8 hf (by omega) (by omega)
  have hFBack9 : backCarry f L 9=0 := back_small f L 9 hf (by omega) (by omega)
  have hA9Eq := zero_forward_growth_output f L 9 hf (by omega) (by omega) hFG
  change a 9+10*backCarry f L 8=output f 9+f 8+backCarry f L 9 at hA9Eq
  have hA9 : a 9=0 := by omega
  have hABit8 := carry_bounded a (L+1) hA.2.2.1 8 (by omega)
  have hALow9 : carry a 9=0 := by
    change (a 8+carry a 8)/10=0
    rw [hA8]
    omega
  have hALow10 : carry a 10=0 := by
    change (a 9+carry a 9)/10=0
    rw [hA9,hALow9]
  have hAOut9 := column_equation a 9
  change output a 9+10*carry a 10=a 9+carry a 9 at hAOut9
  have hABack8 : backCarry a (L+1) 8=0 := back_small a (L+1) 8 hA (by omega) (by omega)
  have hABack9 : backCarry a (L+1) 9=0 := back_small a (L+1) 9 hA (by omega) (by omega)
  have hE9Eq := zero_forward_growth_output a (L+1) 9 hA (by omega) (by omega) hAG
  change e 9+10*backCarry a (L+1) 8=output a 9+a 8+backCarry a (L+1) 9 at hE9Eq
  have hE9 : e 9=8 := by omega
  have hEBit8 := carry_bounded e (L+2) hE.2.2.1 8 (by omega)
  have hELow9 : carry e 9=1 := by
    change (e 8+carry e 8)/10=1
    rw [hE8]
    omega
  have hELow10 : carry e 10=0 := by
    change (e 9+carry e 9)/10=0
    rw [hE9,hELow9]
  have hEOut9 := column_equation e 9
  change output e 9+10*carry e 10=e 9+carry e 9 at hEOut9
  have hEBack8 : backCarry e (L+2) 8=1 := back_high e (L+2) 8 hE (by omega) (by omega)
  have hEBack9 : backCarry e (L+2) 9=0 := back_small e (L+2) 9 hE (by omega) (by omega)
  have hD9Eq := zero_forward_growth_output e (L+2) 9 hE (by omega) (by omega) hEG
  change d 9+10*backCarry e (L+2) 8=output e 9+e 8+backCarry e (L+2) 9 at hD9Eq
  have hD9 : d 9=14 := by omega
  have hDBack9 : backCarry d N 9=1 := back_high d N 9 hD (by dsimp [N]; omega) (by omega)
  have hUBack9 : backCarry u N 9=0 := by
    rcases hPorts with hFour | hFive | hSix
    · omega
    · exact hFive.2.1
    · exact hSix.2.1
  have hDLow9 : carry d 9=1 := by
    change (d 8+carry d 8)/10=1
    rw [hD8,hDLow8]
  have hDLow10 : carry d 10=1 := by
    change (d 9+carry d 9)/10=1
    rw [hD9,hDLow9]
  have hU9Eq := nongrowing_balance d N 9 hD (by dsimp [N]; omega) hDNg
  change u 9+10*(carry d 10+backCarry d N 9)=
    2*d 9+carry d 9+backCarry d N 10 at hU9Eq
  have hU9BackBounds := zero_forward_back_bounds u N 9 hU (by dsimp [N]; omega)
  change 10*backCarry u N 9≤u 9+backCarry u N 10 ∧
    u 9+backCarry u N 10≤10*backCarry u N 9+9 at hU9BackBounds
  have hU9 : u 9=9 := by omega
  have hDBack10 : backCarry d N 10=0 := by omega
  have hUBack10 : backCarry u N 10=0 := by omega
  have hD10Eq := zero_forward_growth_output e (L+2) 10 hE (by omega) (by omega) hEG
  change d 10+10*backCarry e (L+2) 9=
    output e 10+e 9+backCarry e (L+2) 10 at hD10Eq
  have hD10Lower : 8≤d 10 := by omega
  have hD10BackBounds := zero_forward_back_bounds d N 10 hD (by dsimp [N]; omega)
  change 10*backCarry d N 10≤d 10+backCarry d N 11 ∧
    d 10+backCarry d N 11≤10*backCarry d N 10+9 at hD10BackBounds
  have hD10LowBounds := zero_forward_low_bounds d 10
  change 10*carry d 11≤d 10+carry d 10 ∧
    d 10+carry d 10≤10*carry d 11+9 at hD10LowBounds
  have hU10Eq := nongrowing_balance d N 10 hD (by dsimp [N]; omega) hDNg
  change u 10+10*(carry d 11+backCarry d N 10)=
    2*d 10+carry d 10+backCarry d N 11 at hU10Eq
  have hU10BackBounds := zero_forward_back_bounds u N 10 hU (by dsimp [N]; omega)
  change 10*backCarry u N 10≤u 10+backCarry u N 11 ∧
    u 10+backCarry u N 11≤10*backCarry u N 10+9 at hU10BackBounds
  have hD10 : d 10=9 := by omega
  have hDLow11 : carry d 11=1 := by omega
  have hDBack11 : backCarry d N 11=0 := by omega
  have hU10 : u 10=9 := by omega
  have hUBack11 : backCarry u N 11=0 := by omega
  have hDBack8 : backCarry d N 8=1 :=
    back_high d N 8 hD (by dsimp [N]; omega) (by omega)
  have hU8Eq := nongrowing_balance d N 8 hD (by dsimp [N]; omega) hDNg
  change u 8+10*(carry d 9+backCarry d N 8)=
    2*d 8+carry d 8+backCarry d N 9 at hU8Eq
  have hU8 : u 8=3 := by omega
  have hULow8 : carry u 8=1 := by
    change (u 7+carry u 7)/10=1
    rw [hU7,hULow7]
  have hULow9 : carry u 9=0 := by
    change (u 8+carry u 8)/10=0
    rw [hU8,hULow8]
  have hULow10 : carry u 10=0 := by
    change (u 9+carry u 9)/10=0
    rw [hU9,hULow9]
  have hULow11 : carry u 11=0 := by
    change (u 10+carry u 10)/10=0
    rw [hU10,hULow10]
  have hUBack8 : backCarry u N 8=0 :=
    back_small u N 8 hU (by dsimp [N]; omega) (by omega)
  have hR8Eq := nongrowing_balance u N 8 hU (by dsimp [N]; omega) hUNg
  change r 8+10*(carry u 9+backCarry u N 8)=
    2*u 8+carry u 8+backCarry u N 9 at hR8Eq
  have hR9Eq := nongrowing_balance u N 9 hU (by dsimp [N]; omega) hUNg
  change r 9+10*(carry u 10+backCarry u N 9)=
    2*u 9+carry u 9+backCarry u N 10 at hR9Eq
  have hR10Eq := nongrowing_balance u N 10 hU (by dsimp [N]; omega) hUNg
  change r 10+10*(carry u 11+backCarry u N 10)=
    2*u 10+carry u 10+backCarry u N 11 at hR10Eq
  have hR8 : r 8=7 := by omega
  have hR9 : r 9=18 := by omega
  have hR10 : r 10=18 := by omega
  have hRBack8 : backCarry r N 8=0 :=
    back_small r N 8 hR (by dsimp [N]; omega) (by omega)
  have hRBack9 : backCarry r N 9=1 :=
    back_high r N 9 hR (by dsimp [N]; omega) (by omega)
  have hRBack10 : backCarry r N 10=1 :=
    back_high r N 10 hR (by dsimp [N]; omega) (by omega)
  have hRLow8 : carry r 8=1 := by
    change (r 7+carry r 7)/10=1
    rw [hR7,hRLow7]
  have hRLow9 : carry r 9=0 := by
    change (r 8+carry r 8)/10=0
    rw [hR8,hRLow8]
  have hRLow10 : carry r 10=1 := by
    change (r 9+carry r 9)/10=1
    rw [hR9,hRLow9]
  have hRLow11 : carry r 11=1 := by
    change (r 10+carry r 10)/10=1
    rw [hR10,hRLow10]
  have hQ8Eq := nongrowing_balance r N 8 hR (by dsimp [N]; omega) hRNg
  change q 8+10*(carry r 9+backCarry r N 8)=
    2*r 8+carry r 8+backCarry r N 9 at hQ8Eq
  have hQ9Eq := nongrowing_balance r N 9 hR (by dsimp [N]; omega) hRNg
  change q 9+10*(carry r 10+backCarry r N 9)=
    2*r 9+carry r 9+backCarry r N 10 at hQ9Eq
  have hQ10Eq := nongrowing_balance r N 10 hR (by dsimp [N]; omega) hRNg
  change q 10+10*(carry r 11+backCarry r N 10)=
    2*r 10+carry r 10+backCarry r N 11 at hQ10Eq
  have hQ8 : q 8=16 := by omega
  have hQ9 : q 9=17 := by omega
  have hQ10Affine : q 10=17+backCarry r N 11 := by omega
  have hRBack11Bit := back_bit r N 11 hR
  have hQLow8 : carry q 8=0 := by
    change (q 7+carry q 7)/10=0
    rw [hQ7,hQLow7]
  have hQLow9 : carry q 9=1 := by
    change (q 8+carry q 8)/10=1
    rw [hQ8,hQLow8]
  have hQLow10 : carry q 10=1 := by
    change (q 9+carry q 9)/10=1
    rw [hQ9,hQLow9]
  have hQLow11 : carry q 11=1 := by
    change (q 10+carry q 10)/10=1
    rw [hQ10Affine,hQLow10]
    omega
  have hQBack8 : backCarry q N 8=1 :=
    back_high q N 8 hQ (by dsimp [N]; omega) (by omega)
  have hQBack9 : backCarry q N 9=1 :=
    back_high q N 9 hQ (by dsimp [N]; omega) (by omega)
  have hQBack10 : backCarry q N 10=1 :=
    back_high q N 10 hQ (by dsimp [N]; omega) (by omega)
  have hS8Six : s 8=6 := by omega
  have hSLow9 : carry s 9=0 := by
    change (s 8+carry s 8)/10=0
    rw [hS8Six,hSLow8]
  have hS9Eq := growing_balance q N 9 hQ (by omega) (by dsimp [N]; omega) hQG
  change s 9+10*(carry q 10+backCarry q N 8)=
    q 9+q 8+carry q 9+backCarry q N 9 at hS9Eq
  have hS10Eq := growing_balance q N 10 hQ (by omega) (by dsimp [N]; omega) hQG
  change s 10+10*(carry q 11+backCarry q N 9)=
    q 10+q 9+carry q 10+backCarry q N 10 at hS10Eq
  have hS9 : s 9=15 := by omega
  have hS10Affine : s 10=16+backCarry r N 11 := by omega
  have hSLow10 : carry s 10=1 := by
    change (s 9+carry s 9)/10=1
    rw [hS9,hSLow9]
  have hRBack11 : backCarry r N 11=0 := by
    apply Classical.byContradiction
    intro hNotZero
    have hOne : backCarry r N 11=1 := by omega
    have hSeventeen : s 10=17 := by omega
    rw [hSeventeen] at hGuard10
    simp only [_root_.Direct196Nongrowth.DoubleLowGuard] at hGuard10
    omega
  have hS10 : s 10=16 := by omega
  have hR11BackBounds := zero_forward_back_bounds r N 11 hR (by dsimp [N]; omega)
  change 10*backCarry r N 11≤r 11+backCarry r N 12 ∧
    r 11+backCarry r N 12≤10*backCarry r N 11+9 at hR11BackBounds
  have hU11BackBounds := zero_forward_back_bounds u N 11 hU (by dsimp [N]; omega)
  change 10*backCarry u N 11≤u 11+backCarry u N 12 ∧
    u 11+backCarry u N 12≤10*backCarry u N 11+9 at hU11BackBounds
  have hULow12 : carry u 12=0 := by
    change (u 11+carry u 11)/10=0
    rw [hULow11]
    omega
  have hR11Eq := nongrowing_balance u N 11 hU (by dsimp [N]; omega) hUNg
  change r 11+10*(carry u 12+backCarry u N 11)=
    2*u 11+carry u 11+backCarry u N 12 at hR11Eq
  have hU11Small : u 11≤4 := by omega
  have hD11BackBounds := zero_forward_back_bounds d N 11 hD (by dsimp [N]; omega)
  change 10*backCarry d N 11≤d 11+backCarry d N 12 ∧
    d 11+backCarry d N 12≤10*backCarry d N 11+9 at hD11BackBounds
  have hD11LowBounds := zero_forward_low_bounds d 11
  change 10*carry d 12≤d 11+carry d 11 ∧
    d 11+carry d 11≤10*carry d 12+9 at hD11LowBounds
  have hU11Eq := nongrowing_balance d N 11 hD (by dsimp [N]; omega) hDNg
  change u 11+10*(carry d 12+backCarry d N 11)=
    2*d 11+carry d 11+backCarry d N 12 at hU11Eq
  have hD11Small : d 11≤1 := by omega
  have hA10Eq := zero_forward_growth_output f L 10 hf (by omega) (by omega) hFG
  change a 10+10*backCarry f L 9=
    output f 10+f 9+backCarry f L 10 at hA10Eq
  have hE10Eq := zero_forward_growth_output a (L+1) 10 hA (by omega) (by omega) hAG
  change e 10+10*backCarry a (L+1) 9=
    output a 10+a 9+backCarry a (L+1) 10 at hE10Eq
  have hFOut10 := column_equation f 10
  change output f 10+10*carry f 11=f 10+carry f 10 at hFOut10
  have hAOut10 := column_equation a 10
  change output a 10+10*carry a 11=a 10+carry a 10 at hAOut10
  have hEOut10 := column_equation e 10
  change output e 10+10*carry e 11=e 10+carry e 10 at hEOut10
  have hFOut10Bound := output_bounded f 10
  have hAOut10Bound := output_bounded a 10
  have hEOut10Bound := output_bounded e 10
  have hF10Bound := hf.2.2.1 10 (by omega)
  have hFBack10Bit := back_bit f L 10 hf
  have hFBack11Bit := back_bit f L 11 hf
  have hABack10Bit := back_bit a (L+1) 10 hA
  have hABack11Bit := back_bit a (L+1) 11 hA
  have hEBack10Bit := back_bit e (L+2) 10 hE
  have hEBack11Bit := back_bit e (L+2) 11 hE
  have hF10BackBounds := zero_forward_back_bounds f L 10 hf (by omega)
  change 10*backCarry f L 10≤f 10+backCarry f L 11 ∧
    f 10+backCarry f L 11≤10*backCarry f L 10+9 at hF10BackBounds
  have hA10BackBounds := zero_forward_back_bounds a (L+1) 10 hA (by omega)
  change 10*backCarry a (L+1) 10≤a 10+backCarry a (L+1) 11 ∧
    a 10+backCarry a (L+1) 11≤10*backCarry a (L+1) 10+9 at hA10BackBounds
  have hE10BackBounds := zero_forward_back_bounds e (L+2) 10 hE (by omega)
  change 10*backCarry e (L+2) 10≤e 10+backCarry e (L+2) 11 ∧
    e 10+backCarry e (L+2) 11≤10*backCarry e (L+2) 10+9 at hE10BackBounds
  have hA10Small : a 10≤10 := by omega
  have hE10Small : e 10≤10 := by omega
  have hE10Cases : e 10=1 ∨ e 10=10 := by omega
  have hA10Cases : a 10=1 ∨ a 10=9 ∨ a 10=10 := by omega
  have hF10Cases : f 10=1 ∨ f 10=9 ∨ f 10=10 ∨ f 10=18 := by omega
  have hA10NotOne : a 10≠1 := by
    intro hA10One
    have hABack10Zero : backCarry a (L+1) 10=0 := by omega
    have hALow11Zero : carry a 11=0 := by omega
    have hE10One : e 10=1 := by omega
    have hEBack10Zero : backCarry e (L+2) 10=0 := by omega
    have hELow11Zero : carry e 11=0 := by omega
    have hE11Eq := zero_forward_growth_output a (L+1) 11 hA (by omega) (by omega) hAG
    change e 11+10*backCarry a (L+1) 10=
      output a 11+a 10+backCarry a (L+1) 11 at hE11Eq
    have hE11Positive : 1≤e 11 := by omega
    have hD11Eq := zero_forward_growth_output e (L+2) 11 hE (by omega) (by omega) hEG
    change d 11+10*backCarry e (L+2) 10=
      output e 11+e 10+backCarry e (L+2) 11 at hD11Eq
    have hEOut11Zero : output e 11=0 := by omega
    have hEBack11Zero : backCarry e (L+2) 11=0 := by omega
    have hE11BackBounds := zero_forward_back_bounds e (L+2) 11 hE (by omega)
    change 10*backCarry e (L+2) 11≤e 11+backCarry e (L+2) 12 ∧
      e 11+backCarry e (L+2) 12≤10*backCarry e (L+2) 11+9 at hE11BackBounds
    have hEOut11 := column_equation e 11
    change output e 11+10*carry e 12=e 11+carry e 11 at hEOut11
    omega
  have hF10Final : f 10=9 ∨ f 10=18 := by omega
  have hCommonQ10 : q 10=17 := by
    simpa only [hRBack11,Nat.add_zero] using hQ10Affine
  have hCommonSLow11 : carry s 11=1 := by
    change (s 10+carry s 10)/10=1
    rw [hS10,hSLow10]
  have hCommonSWidth : nextWidth s (N+1)=N+1 := by
    unfold nextWidth
    exact if_pos hSNg
  have hCommonV : Admissible (N+1) v := by
    have hv := NormalizationBridge.admissible_next s (N+1) hS
    rw [hCommonSWidth] at hv
    exact hv
  rcases common_ports_room L hRoom with ⟨hCommonRoom9,hCommonRoom10⟩
  have hCommonSBack9 : backCarry s (N+1) 9=1 :=
    back_high s (N+1) 9 hS
      (by simpa only [N,Nat.add_assoc] using hCommonRoom9)
      (by rw [hS9]; decide)
  have hCommonSBack10 : backCarry s (N+1) 10=1 :=
    back_high s (N+1) 10 hS
      (by simpa only [N,Nat.add_assoc] using hCommonRoom10)
      (by rw [hS10]; decide)
  have hCommonV9Eq := nongrowing_balance s (N+1) 9 hS
    (by simpa only [N,Nat.add_assoc] using hCommonRoom9) hSNg
  change v 9+10*(carry s 10+backCarry s (N+1) 9)=
    2*s 9+carry s 9+backCarry s (N+1) 10 at hCommonV9Eq
  have hCommonV9 : v 9=11 := by
    exact Nat.add_right_cancel
      (show v 9+20=11+20 by
        simpa only [hSLow10,hCommonSBack9,hS9,hSLow9,hCommonSBack10] using hCommonV9Eq)
  have hCommonVLow9Bit := carry_bounded v (N+1) hCommonV.2.2.1 9
    (by exact Nat.le_of_lt (by simpa only [N,Nat.add_assoc] using hCommonRoom9))
  have hCommonVLow10 : carry v 10=1 := by
    change (v 9+carry v 9)/10=1
    rw [hCommonV9]
    exact common_ports_eleven_low (carry v 9) hCommonVLow9Bit
  exact ⟨hF10Final,hD10,hD11Small,hS9,hS10,hCommonQ10,
    hDLow11,hULow11,hRLow11,hQLow11,hCommonSLow11,hSLow10,hCommonVLow10,
    hUBack11,hRBack11⟩


#print axioms high_seventeen_double_zero_common_future_ports

#print axioms high_seventeen_zero_forward_guard_profiles
theorem high_seventeen_double_zero_initial_growth
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 12≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) (hF9 : f 9=0) :
    let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧
    Admissible (L+1) a ∧ Admissible (L+2) e ∧ Admissible (L+3) d ∧
    a 8=8 ∧ e 8=15 ∧ a 9=0 ∧ e 9=8 ∧
    carry f 10=0 ∧ carry a 10=0 ∧ carry e 10=0 := by
  let a := nextColumns f L
  let e := nextColumns a (L+1)
  let d := nextColumns e (L+2)
  change carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧
    Admissible (L+1) a ∧ Admissible (L+2) e ∧ Admissible (L+3) d ∧
    a 8=8 ∧ e 8=15 ∧ a 9=0 ∧ e 9=8 ∧
    carry f 10=0 ∧ carry a 10=0 ∧ carry e 10=0
  have hF0Value : f 0=18 := by
    exact congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
  have hF1Value : f 1=16 := by
    exact congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
  have hF2Value : f 2=13 := by
    exact congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
  have hF3Value : f 3=5 := by
    exact congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
  have hF4Value : f 4=17 := by
    exact congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
  have hF5Value : f 5=6 := by
    exact congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
  have hF6Value : f 6=9 := by
    exact congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
  have hFPrefix9 : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8]=
      [18,16,13,5,17,6,9,17,0] := by
    rw [hF0Value,hF1Value,hF2Value,hF3Value,hF4Value,hF5Value,hF6Value,hF7,hF8]
  obtain ⟨hFG,hwF,hA,hAPrefix9⟩ :=
    frame_F_seventeen_zero f L hf (by omega) hFPrefix9
  obtain ⟨hAG,hwA,hE,hEPrefix9⟩ :=
    frame_A_seven_eight a (L+1) hA (by omega) hAPrefix9
  obtain ⟨hEG,hwE,hD,hDPrefix9⟩ :=
    frame_E_fourteen_fifteen e (L+2) hE (by omega) hEPrefix9
  have hA8 : a 8=8 := by
    exact congrArg (fun xs : List Nat => xs[8]?.getD 0) hAPrefix9
  have hE8 : e 8=15 := by
    exact congrArg (fun xs : List Nat => xs[8]?.getD 0) hEPrefix9
  have hFBit8 := carry_bounded f L hf.2.2.1 8 (by omega)
  have hFLow9 : carry f 9=0 := by
    change (f 8+carry f 8)/10=0
    rw [hF8]
    omega
  have hFLow10 : carry f 10=0 := by
    change (f 9+carry f 9)/10=0
    rw [hF9,hFLow9]
  have hFOut9 := column_equation f 9
  change output f 9+10*carry f 10=f 9+carry f 9 at hFOut9
  have hFBack8 : backCarry f L 8=0 := back_small f L 8 hf (by omega) (by omega)
  have hFBack9 : backCarry f L 9=0 := back_small f L 9 hf (by omega) (by omega)
  have hA9Eq := zero_forward_growth_output f L 9 hf (by omega) (by omega) hFG
  change a 9+10*backCarry f L 8=output f 9+f 8+backCarry f L 9 at hA9Eq
  have hA9 : a 9=0 := by omega
  have hABit8 := carry_bounded a (L+1) hA.2.2.1 8 (by omega)
  have hALow9 : carry a 9=0 := by
    change (a 8+carry a 8)/10=0
    rw [hA8]
    omega
  have hALow10 : carry a 10=0 := by
    change (a 9+carry a 9)/10=0
    rw [hA9,hALow9]
  have hAOut9 := column_equation a 9
  change output a 9+10*carry a 10=a 9+carry a 9 at hAOut9
  have hABack8 : backCarry a (L+1) 8=0 := back_small a (L+1) 8 hA (by omega) (by omega)
  have hABack9 : backCarry a (L+1) 9=0 := back_small a (L+1) 9 hA (by omega) (by omega)
  have hE9Eq := zero_forward_growth_output a (L+1) 9 hA (by omega) (by omega) hAG
  change e 9+10*backCarry a (L+1) 8=output a 9+a 8+backCarry a (L+1) 9 at hE9Eq
  have hE9 : e 9=8 := by omega
  have hEBit8 := carry_bounded e (L+2) hE.2.2.1 8 (by omega)
  have hELow9 : carry e 9=1 := by
    change (e 8+carry e 8)/10=1
    rw [hE8]
    omega
  have hELow10 : carry e 10=0 := by
    change (e 9+carry e 9)/10=0
    rw [hE9,hELow9]
  exact ⟨hFG,hAG,hEG,hA,hE,hD,hA8,hE8,hA9,hE9,hFLow10,hALow10,hELow10⟩

#print axioms high_seventeen_double_zero_initial_growth

theorem high_seventeen_zero_full_frame
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 9≤L)
    (hPrefix : [f 0,f 1,f 2,f 3,f 4,f 5,f 6]=[18,16,13,5,17,6,9])
    (hF7 : f 7=17) (hF8 : f 8=0) :
    let N := L+3
    let a := nextColumns f L
    let e := nextColumns a (L+1)
    let d := nextColumns e (L+2)
    let u := nextColumns d N
    let r := nextColumns u N
    let q := nextColumns r N
    let s := nextColumns q N
    let v := nextColumns s (N+1)
    iterPairs f L 7=(N+1,s) ∧
    carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧
    carry d N=0 ∧ carry u N=0 ∧ carry r N=0 ∧ carry q N=1 ∧
    Admissible (L+1) a ∧ Admissible (L+2) e ∧
    Admissible N d ∧ Admissible N u ∧ Admissible N r ∧ Admissible N q ∧
    Admissible (N+1) s ∧ Admissible (N+1) v ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0 := by
  let N := L+3
  let a := nextColumns f L
  let e := nextColumns a (L+1)
  let d := nextColumns e (L+2)
  let u := nextColumns d N
  let r := nextColumns u N
  let q := nextColumns r N
  let s := nextColumns q N
  let v := nextColumns s (N+1)
  change iterPairs f L 7=(N+1,s) ∧
    carry f L=1 ∧ carry a (L+1)=1 ∧ carry e (L+2)=1 ∧
    carry d N=0 ∧ carry u N=0 ∧ carry r N=0 ∧ carry q N=1 ∧
    Admissible (L+1) a ∧ Admissible (L+2) e ∧
    Admissible N d ∧ Admissible N u ∧ Admissible N r ∧ Admissible N q ∧
    Admissible (N+1) s ∧ Admissible (N+1) v ∧
    carry s (N+1)=0 ∧ carry v (N+1)=0 ∧
    carry (nextColumns v (N+1)) (N+1)=0
  have hBase := high_seventeen_zero_forward_guard_profiles
    f L hf (by omega) hPrefix hF7 hF8
  rcases hBase with
    ⟨hSame,hS,hSNg,hVNg,hWNg,hD7,_hD8,hU7,hR7,_hQ7,
      _hS7,_hSLow7,_hSLow8,_hS8,_hOldRestrict⟩
  have hF0Value : f 0=18 := by
    exact congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
  have hF1Value : f 1=16 := by
    exact congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
  have hF2Value : f 2=13 := by
    exact congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
  have hF3Value : f 3=5 := by
    exact congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
  have hF4Value : f 4=17 := by
    exact congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
  have hF5Value : f 5=6 := by
    exact congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
  have hF6Value : f 6=9 := by
    exact congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
  have hFPrefix9 : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8]=
      [18,16,13,5,17,6,9,17,0] := by
    rw [hF0Value,hF1Value,hF2Value,hF3Value,hF4Value,hF5Value,hF6Value,hF7,hF8]
  obtain ⟨hFG,_hwF,hA,hAPrefix9⟩ :=
    frame_F_seventeen_zero f L hf (by omega) hFPrefix9
  obtain ⟨hAG,_hwA,hE,hEPrefix9⟩ :=
    frame_A_seven_eight a (L+1) hA (by omega) hAPrefix9
  obtain ⟨hEG,_hwE,hD,hDPrefix9⟩ :=
    frame_E_fourteen_fifteen e (L+2) hE (by omega) hEPrefix9
  have hDPrefix : [d 0,d 1,d 2,d 3,d 4,d 5,d 6]=[1,7,15,11,6,14,2] := by
    exact congrArg (fun xs : List Nat => xs.take 7) hDPrefix9
  obtain ⟨hDNg,_hwD,hU,hUPrefix,_hDLow8,_hU7Raw⟩ :=
    frame_D_high d N hD (by dsimp [N]; omega) hDPrefix (by omega)
  obtain ⟨hUNg,_hwU,hR,hRPrefix,hR6Raw,_hULow7⟩ :=
    frame_U_five u N hU (by dsimp [N]; omega) hUPrefix
  change r 6=10+backCarry u N 7 at hR6Raw
  have hUBack7 : backCarry u N 7=1 :=
    back_high u N 7 hU (by dsimp [N]; omega) (by omega)
  have hR6 : r 6=11 := by omega
  obtain ⟨hRNg,_hwR,hQ,hQPrefix,hQ6Raw,_hRLow7⟩ :=
    frame_R_ten_eleven r N hR (by dsimp [N]; omega) hRPrefix (by omega)
  change q 6+19=2*r 6+backCarry r N 7 at hQ6Raw
  have hRBack7 : backCarry r N 7=1 :=
    back_high r N 7 hR (by dsimp [N]; omega) (by omega)
  have hQ6 : q 6=4 := by omega
  obtain ⟨hQG,_hwQ,_hS,_hSPrefix,_hS6,_hSLow6,_hQLow7⟩ :=
    frame_Q_one_four q N hQ (by dsimp [N]; omega) hQPrefix (by omega)
  have hSWidth : nextWidth s (N+1)=N+1 := by
    unfold nextWidth
    exact if_pos hSNg
  have hV : Admissible (N+1) v := by
    have hv := NormalizationBridge.admissible_next s (N+1) hS
    rw [hSWidth] at hv
    exact hv
  exact ⟨hSame,hFG,hAG,hEG,hDNg,hUNg,hRNg,hQG,
    hA,hE,hD,hU,hR,hQ,hS,hV,hSNg,hVNg,hWNg⟩
#print axioms high_seventeen_zero_full_frame

end P196.Direct196Nongrowth.HighSeventeenZeroForwardGuard
