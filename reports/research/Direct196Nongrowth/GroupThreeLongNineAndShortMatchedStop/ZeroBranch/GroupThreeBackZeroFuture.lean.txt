import P196.Foundations.LychrelDigitSums

/-! Arbitrary-width back-six-zero branch of the retained F prefix. Exact low and
reflected carries produce the Q14 prefix, a forbidden S coefficient13, and
three later nongrowth clocks. Source only; no occurrence or native claim. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GroupThreeBackZeroFuture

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

private theorem frame_F
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 13 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBack6 : backCarry q L 6 = 0) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9] = [9, 16, 11, 9, 13, 14, 15, 18, 18, 18] := by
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
  have hp9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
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
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hp9, hl9]
  have hb6 : backCarry q L 6 = 0 := hBack6
  have hb7 : backCarry q L 7 = 0 :=
    (back_nine_step q L 6 hq (by omega) hp6).symm.trans hb6
  have hb8 : backCarry q L 8 = 0 :=
    (back_nine_step q L 7 hq (by omega) hp7).symm.trans hb7
  have hb9 : backCarry q L 9 = 0 :=
    (back_nine_step q L 8 hq (by omega) hp8).symm.trans hb8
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
  have hy8 : nextColumns q L 8 = 18 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  have hy9 : nextColumns q L 9 = 18 := by
    have he := growing_balance q L 9 hq (by omega) (by omega) hClock
    change nextColumns q L 9 + 10 * (carry q 10 + backCarry q L 8) =
      q 9 + q 8 + carry q 9 + backCarry q L 9 at he
    rw [hp9, hp8, hl10, hb8, hl9, hb9] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]⟩

private theorem frame_A
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 10 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9] = [9, 16, 11, 9, 13, 14, 15, 18, 18, 18]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9] = [10, 6, 9, 2, 4, 9, 11, 15, 18, 18] := by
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
  have hp8 : q 8 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hp9 : q 9 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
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
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hp9, hl9]
  have hb9 : backCarry q L 9 = 1 := 
    back_high q L 9 hq (by omega) (by omega)
  have hb8 : backCarry q L 8 = 1 := 
    back_high q L 8 hq (by omega) (by omega)
  have hb7 : backCarry q L 7 = 1 := 
    back_high q L 7 hq (by omega) (by omega)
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
  have hy8 : nextColumns q L 8 = 18 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  have hy9 : nextColumns q L 9 = 18 := by
    have he := growing_balance q L 9 hq (by omega) (by omega) hClock
    change nextColumns q L 9 + 10 * (carry q 10 + backCarry q L 8) =
      q 9 + q 8 + carry q 9 + backCarry q L 9 at he
    rw [hp9, hp8, hl10, hb8, hl9, hb9] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]⟩

private theorem frame_E
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 10 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9] = [10, 6, 9, 2, 4, 9, 11, 15, 18, 18]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9] = [1, 7, 15, 11, 6, 14, 1, 8, 15, 18] := by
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
  have hp8 : q 8 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hp9 : q 9 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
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
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hp9, hl9]
  have hb9 : backCarry q L 9 = 1 := 
    back_high q L 9 hq (by omega) (by omega)
  have hb8 : backCarry q L 8 = 1 := 
    back_high q L 8 hq (by omega) (by omega)
  have hb7 : backCarry q L 7 = 1 := 
    back_high q L 7 hq (by omega) (by omega)
  have hb6 : backCarry q L 6 = 1 := 
    back_high q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    have he := back_step q L 5 hq (by omega)
    rw [hp5, hb6] at he
    exact he
  have hb4 : backCarry q L 4 = 0 := 
    back_small q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 0 := 
    back_small q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 0 := by
    have he := back_step q L 2 hq (by omega)
    rw [hp2, hb3] at he
    exact he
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
  have hy8 : nextColumns q L 8 = 15 := by
    have he := growing_balance q L 8 hq (by omega) (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 7) =
      q 8 + q 7 + carry q 8 + backCarry q L 8 at he
    rw [hp8, hp7, hl9, hb7, hl8, hb8] at he
    omega
  have hy9 : nextColumns q L 9 = 18 := by
    have he := growing_balance q L 9 hq (by omega) (by omega) hClock
    change nextColumns q L 9 + 10 * (carry q 10 + backCarry q L 8) =
      q 9 + q 8 + carry q 9 + backCarry q L 9 at he
    rw [hp9, hp8, hl10, hb8, hl9, hb9] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9]⟩

private theorem frame_D
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 10 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9] = [1, 7, 15, 11, 6, 14, 1, 8, 15, 18]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8] = [2, 15, 11, 3, 14, 8, 3, 17, 11] := by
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
  have hp8 : q 8 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hp9 : q 9 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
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
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hp8, hl8]
  have hb9 : backCarry q L 9 = 1 := 
    back_high q L 9 hq (by omega) (by omega)
  have hb8 : backCarry q L 8 = 1 := 
    back_high q L 8 hq (by omega) (by omega)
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
  have hy7 : nextColumns q L 7 = 17 := by
    have he := nongrowing_balance q L 7 hq (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) =
      2 * q 7 + carry q 7 + backCarry q L 8 at he
    rw [hp7, hl8, hb7, hl7, hb8] at he
    omega
  have hy8 : nextColumns q L 8 = 11 := by
    have he := nongrowing_balance q L 8 hq (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 8) =
      2 * q 8 + carry q 8 + backCarry q L 9 at he
    rw [hp8, hl9, hb8, hl8, hb9] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8]⟩

private theorem frame_U
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 9 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8] = [2, 15, 11, 3, 14, 8, 3, 17, 11]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7] = [5, 11, 3, 8, 8, 17, 7, 15] ∧
    nextColumns q L 8 = 3 + backCarry q L 9 ∧
    nextColumns q L 8 ≤ 4 := by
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
  have hp7 : q 7 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hp8 : q 8 = 11 := by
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
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hp8, hl8]
  have hb8 : backCarry q L 8 = 1 := 
    back_high q L 8 hq (by omega) (by omega)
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
  have hy7 : nextColumns q L 7 = 15 := by
    have he := nongrowing_balance q L 7 hq (by omega) hClock
    change nextColumns q L 7 + 10 * (carry q 8 + backCarry q L 7) =
      2 * q 7 + carry q 7 + backCarry q L 8 at he
    rw [hp7, hl8, hb7, hl7, hb8] at he
    omega
  have hEdge : nextColumns q L 8 = 3 + backCarry q L 9 := by
    have he := nongrowing_balance q L 8 hq (by omega) hClock
    change nextColumns q L 8 + 10 * (carry q 9 + backCarry q L 8) =
      2 * q 8 + carry q 8 + backCarry q L 9 at he
    rw [hp8, hl9, hb8, hl8] at he
    omega
  have hBound : nextColumns q L 8 ≤ 4 := by
    have he := back_bit q L 9 hq
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7], hEdge, hBound⟩

private theorem frame_R
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 8 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] = [5, 11, 3, 8, 8, 17, 7, 15]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6] = [11, 2, 7, 16, 17, 14, 16] := by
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
  have hp7 : q 7 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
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
  have hb7 : backCarry q L 7 = 1 := 
    back_high q L 7 hq (by omega) (by omega)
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
  have hy6 : nextColumns q L 6 = 16 := by
    have he := nongrowing_balance q L 6 hq (by omega) hClock
    change nextColumns q L 6 + 10 * (carry q 7 + backCarry q L 6) =
      2 * q 6 + carry q 6 + backCarry q L 7 at he
    rw [hp6, hl7, hb6, hl6, hb7] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6]⟩

private theorem frame_Q
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16]) :
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
    Admissible (L + 1) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6] = [2, 4, 9, 14, 15, 13, 12] := by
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
  have hp5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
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
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hp6, hl6]
  have hb6 : backCarry q L 6 = 1 := 
    back_high q L 6 hq (by omega) (by omega)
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
  have hy5 : nextColumns q L 5 = 13 := by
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
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6]⟩

private theorem frame_S
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [2, 4, 9, 14, 15, 13, 12]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5] = [4, 9, 9, 9, 12, 8] := by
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
  have hp5 : q 5 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hp6 : q 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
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
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hp5, hl5]
  have hb6 : backCarry q L 6 = 1 := 
    back_high q L 6 hq (by omega) (by omega)
  have hb5 : backCarry q L 5 = 1 := 
    back_high q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 1 := 
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 := 
    back_high q L 3 hq (by omega) (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    have he := back_step q L 2 hq (by omega)
    rw [hp2, hb3] at he
    exact he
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
  have hy4 : nextColumns q L 4 = 12 := by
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
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4, hy5]⟩

private theorem frame_T
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5] = [4, 9, 9, 9, 12, 8]) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    Admissible (L) (nextColumns q L) ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4] = [9, 9, 9, 9, 4] := by
  have hp0 : q 0 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hp5 : q 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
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
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hp3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hp4, hl4]
  have hb5 : backCarry q L 5 = 0 := 
    back_small q L 5 hq (by omega) (by omega)
  have hb4 : backCarry q L 4 = 1 := 
    back_high q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    have he := back_step q L 3 hq (by omega)
    rw [hp3, hb4] at he
    exact he
  have hb2 : backCarry q L 2 = 1 := by
    have he := back_step q L 2 hq (by omega)
    rw [hp2, hb3] at he
    exact he
  have hb1 : backCarry q L 1 = 1 := by
    have he := back_step q L 1 hq (by omega)
    rw [hp1, hb2] at he
    exact he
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
  have hy0 : nextColumns q L 0 = 9 := by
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
  have hy4 : nextColumns q L 4 = 4 := by
    have he := nongrowing_balance q L 4 hq (by omega) hClock
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
      2 * q 4 + carry q 4 + backCarry q L 5 at he
    rw [hp4, hl5, hb4, hl4, hb5] at he
    omega
  exact ⟨hClock, hWidth, hNext, by rw [hy0, hy1, hy2, hy3, hy4]⟩

private theorem frame_W
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4] = [9, 9, 9, 9, 4]) :
    carry q L = 0 ∧ nextWidth q L = L := by
  have hp0 : q 0 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hp1 : q 1 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hp2 : q 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hp3 : q 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hp4 : q 4 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hb4 : backCarry q L 4 = 0 := 
    back_small q L 4 hq (by omega) (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    have he := back_step q L 3 hq (by omega)
    rw [hp3, hb4] at he
    exact he
  have hb2 : backCarry q L 2 = 0 := by
    have he := back_step q L 2 hq (by omega)
    rw [hp2, hb3] at he
    exact he
  have hb1 : backCarry q L 1 = 0 := by
    have he := back_step q L 1 hq (by omega)
    rw [hp1, hb2] at he
    exact he
  have hb0 : backCarry q L 0 = 0 := by
    have he := back_step q L 0 hq (by omega)
    rw [hp0, hb1] at he
    exact he
  have hClock : carry q L = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hWidth : nextWidth q L = L := by
    unfold nextWidth
    exact if_pos hClock
  exact ⟨hClock, hWidth⟩

theorem q_fourteen_prefix_forces_fifth_thirteen
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 7 ≤ L)
    (hp : [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16]) :
    let N := L + 1
    let s := nextColumns q L
    let t := nextColumns s N
    let w := nextColumns t N
    carry q L = 1 ∧ nextWidth q L = N ∧ Admissible N s ∧
    carry s N = 0 ∧ nextWidth s N = N ∧ Admissible N t ∧
    carry t N = 0 ∧ nextWidth t N = N ∧ Admissible N w ∧
    carry w N = 0 ∧ nextWidth w N = N ∧
    [s 0, s 1, s 2, s 3, s 4, s 5, s 6] = [2, 4, 9, 14, 15, 13, 12] ∧
    [t 0, t 1, t 2, t 3, t 4, t 5] = [4, 9, 9, 9, 12, 8] ∧
    [w 0, w 1, w 2, w 3, w 4] = [9, 9, 9, 9, 4] ∧
    s 5 = 13 ∧ s 6 = 12 := by
  let s := nextColumns q L
  let t := nextColumns s (L + 1)
  let w := nextColumns t (L + 1)
  obtain ⟨hqg, hwq, hs, hSPrefix⟩ := frame_Q q L hq hL hp
  obtain ⟨hsng, hws, ht, hTPrefix⟩ :=
    frame_S s (L + 1) hs (by omega) hSPrefix
  obtain ⟨htng, hwt, hw, hWPrefix⟩ :=
    frame_T t (L + 1) ht (by omega) hTPrefix
  obtain ⟨hwng, hww⟩ := frame_W w (L + 1) hw (by omega) hWPrefix
  have hs5 : s 5 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hSPrefix
    exact he
  have hs6 : s 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hSPrefix
    exact he
  exact ⟨hqg, hwq, hs, hsng, hws, ht, htng, hwt, hw, hwng, hww,
    hSPrefix, hTPrefix, hWPrefix, hs5, hs6⟩

theorem six_back_zero_forces_fifth_thirteen
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 13 ≤ L)
    (hp : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] =
      [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBack6 : backCarry f L 6 = 0) :
    let a := nextColumns f L
    let e := nextColumns a (L + 1)
    let d := nextColumns e (L + 2)
    let u := nextColumns d (L + 3)
    let r := nextColumns u (L + 3)
    let q := nextColumns r (L + 3)
    let s := nextColumns q (L + 3)
    let t := nextColumns s (L + 4)
    let w := nextColumns t (L + 4)
    carry f L = 1 ∧ carry a (L + 1) = 1 ∧ carry e (L + 2) = 1 ∧
    carry d (L + 3) = 0 ∧ carry u (L + 3) = 0 ∧ carry r (L + 3) = 0 ∧
    carry q (L + 3) = 1 ∧ iterPairs f L 7 = (L + 4, s) ∧
    Admissible (L + 4) s ∧ carry s (L + 4) = 0 ∧
    carry t (L + 4) = 0 ∧ carry w (L + 4) = 0 ∧ s 5 = 13 ∧ s 6 = 12 ∧
    [q 0, q 1, q 2, q 3, q 4, q 5, q 6] = [11, 2, 7, 16, 17, 14, 16] ∧
    [s 0, s 1, s 2, s 3, s 4, s 5, s 6] = [2, 4, 9, 14, 15, 13, 12] ∧
    [t 0, t 1, t 2, t 3, t 4, t 5] = [4, 9, 9, 9, 12, 8] ∧
    [w 0, w 1, w 2, w 3, w 4] = [9, 9, 9, 9, 4] ∧
    r 8 = 3 + backCarry u (L + 3) 9 ∧ r 8 ≤ 4 := by
  let a := nextColumns f L
  let e := nextColumns a (L + 1)
  let d := nextColumns e (L + 2)
  let u := nextColumns d (L + 3)
  let r := nextColumns u (L + 3)
  let q := nextColumns r (L + 3)
  let s := nextColumns q (L + 3)
  let t := nextColumns s (L + 4)
  let w := nextColumns t (L + 4)
  obtain ⟨hFGrow, hwF, hA, hAPrefix⟩ := frame_F f L hf hL hp hBack6
  obtain ⟨hAGrow, hwA0, hE, hEPrefix⟩ :=
    frame_A a (L + 1) hA (by omega) hAPrefix
  have hwA : nextWidth a (L + 1) = L + 2 := hwA0
  obtain ⟨hEGrow, hwE0, hD, hDPrefix⟩ :=
    frame_E e (L + 2) hE (by omega) hEPrefix
  have hwE : nextWidth e (L + 2) = L + 3 := hwE0
  obtain ⟨hDNg, hwD, hU, hUPrefix⟩ :=
    frame_D d (L + 3) hD (by omega) hDPrefix
  obtain ⟨hUNg, hwU, hR, hRPrefix, hR8, hR8Bound⟩ :=
    frame_U u (L + 3) hU (by omega) hUPrefix
  obtain ⟨hRNg, hwR, hQ, hQPrefix⟩ :=
    frame_R r (L + 3) hR (by omega) hRPrefix
  obtain ⟨hQGrow, hwQ0, hS, hSNg, _hwS, _hT, hTNg, _hwT, _hW, hWNg, _hwW,
      hSPrefix, hTPrefix, hWPrefix, hS5, hS6⟩ :=
    q_fourteen_prefix_forces_fifth_thirteen q (L + 3) hQ (by omega) hQPrefix
  have hwQ : nextWidth q (L + 3) = L + 4 := hwQ0
  have hSame : iterPairs f L 7 = (L + 4, s) := by
    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]
  exact ⟨hFGrow, hAGrow, hEGrow, hDNg, hUNg, hRNg, hQGrow, hSame,
    hS, hSNg, hTNg, hWNg, hS5, hS6, hQPrefix, hSPrefix, hTPrefix, hWPrefix,
    hR8, hR8Bound⟩

#print axioms q_fourteen_prefix_forces_fifth_thirteen
#print axioms six_back_zero_forces_fifth_thirteen
end P196.Direct196Nongrowth.GroupThreeBackZeroFuture
