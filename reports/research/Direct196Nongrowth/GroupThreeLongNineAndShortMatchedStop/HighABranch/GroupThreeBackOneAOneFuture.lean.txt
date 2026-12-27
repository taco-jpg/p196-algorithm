import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Actual reflected F carry6=1 and actual reflected A carry7=1. Every later boundary follows from a small column; no chosen tail or interior completion is assumed. SAME iterPairs6/7 yields Qprefix6 and S9=3.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture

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

private theorem frame_F (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 13 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12] = [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hb : backCarry v N 13 = 1) :
    carry v N = 1 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9, nextColumns v N 10, nextColumns v N 11, nextColumns v N 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9] := by
  have hv0 : v 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hv10 : v 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hv11 : v 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hp
    exact he
  have hv12 : v 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 1 := by
    change (v 0 + carry v 0) / 10 = 1
    rw [hv0, hl0]
  have hl2 : carry v 2 = 1 := by
    change (v 1 + carry v 1) / 10 = 1
    rw [hv1, hl1]
  have hl3 : carry v 3 = 1 := by
    change (v 2 + carry v 2) / 10 = 1
    rw [hv2, hl2]
  have hl4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hv3, hl3]
  have hl5 : carry v 5 = 1 := by
    change (v 4 + carry v 4) / 10 = 1
    rw [hv4, hl4]
  have hl6 : carry v 6 = 0 := by
    change (v 5 + carry v 5) / 10 = 0
    rw [hv5, hl5]
  have hl7 : carry v 7 = 0 := by
    change (v 6 + carry v 6) / 10 = 0
    rw [hv6, hl6]
  have hl8 : carry v 8 = 0 := by
    change (v 7 + carry v 7) / 10 = 0
    rw [hv7, hl7]
  have hl9 : carry v 9 = 0 := by
    change (v 8 + carry v 8) / 10 = 0
    rw [hv8, hl8]
  have hl10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    rw [hv9, hl9]
  have hl11 : carry v 11 = 0 := by
    change (v 10 + carry v 10) / 10 = 0
    rw [hv10, hl10]
  have hl12 : carry v 12 = 0 := by
    change (v 11 + carry v 11) / 10 = 0
    rw [hv11, hl11]
  have hl13 : carry v 13 = 0 := by
    change (v 12 + carry v 12) / 10 = 0
    rw [hv12, hl12]
  have hb13 : backCarry v N 13 = 1 := hb
  have hb12 : backCarry v N 12 = 1 := by
    have he := back_step v N 12 hv (by omega)
    rw [hv12, hb13] at he
    exact he
  have hb11 : backCarry v N 11 = 1 := by
    have he := back_step v N 11 hv (by omega)
    rw [hv11, hb12] at he
    exact he
  have hb10 : backCarry v N 10 = 1 := by
    have he := back_step v N 10 hv (by omega)
    rw [hv10, hb11] at he
    exact he
  have hb9 : backCarry v N 9 = 1 := by
    have he := back_step v N 9 hv (by omega)
    rw [hv9, hb10] at he
    exact he
  have hb8 : backCarry v N 8 = 1 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 1 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 1 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 0 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 1 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 0 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 1 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 1 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 1 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 9 := by
    have he := next_column_overflow_outer v N (by omega) hg
    rw [hv0, hl1] at he
    omega
  have hn1 : nextColumns v N 1 = 16 := by
    have he := growing_balance v N 1 hv (by omega) (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 0) =
      v 1 + v 0 + carry v 1 + backCarry v N 1 at he
    rw [hv1, hv0, hl2, hb0, hl1, hb1] at he
    omega
  have hn2 : nextColumns v N 2 = 11 := by
    have he := growing_balance v N 2 hv (by omega) (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 1) =
      v 2 + v 1 + carry v 2 + backCarry v N 2 at he
    rw [hv2, hv1, hl3, hb1, hl2, hb2] at he
    omega
  have hn3 : nextColumns v N 3 = 9 := by
    have he := growing_balance v N 3 hv (by omega) (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 2) =
      v 3 + v 2 + carry v 3 + backCarry v N 3 at he
    rw [hv3, hv2, hl4, hb2, hl3, hb3] at he
    omega
  have hn4 : nextColumns v N 4 = 13 := by
    have he := growing_balance v N 4 hv (by omega) (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 3) =
      v 4 + v 3 + carry v 4 + backCarry v N 4 at he
    rw [hv4, hv3, hl5, hb3, hl4, hb4] at he
    omega
  have hn5 : nextColumns v N 5 = 14 := by
    have he := growing_balance v N 5 hv (by omega) (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 4) =
      v 5 + v 4 + carry v 5 + backCarry v N 5 at he
    rw [hv5, hv4, hl6, hb4, hl5, hb5] at he
    omega
  have hn6 : nextColumns v N 6 = 16 := by
    have he := growing_balance v N 6 hv (by omega) (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 5) =
      v 6 + v 5 + carry v 6 + backCarry v N 6 at he
    rw [hv6, hv5, hl7, hb5, hl6, hb6] at he
    omega
  have hn7 : nextColumns v N 7 = 9 := by
    have he := growing_balance v N 7 hv (by omega) (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 6) =
      v 7 + v 6 + carry v 7 + backCarry v N 7 at he
    rw [hv7, hv6, hl8, hb6, hl7, hb7] at he
    omega
  have hn8 : nextColumns v N 8 = 9 := by
    have he := growing_balance v N 8 hv (by omega) (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 7) =
      v 8 + v 7 + carry v 8 + backCarry v N 8 at he
    rw [hv8, hv7, hl9, hb7, hl8, hb8] at he
    omega
  have hn9 : nextColumns v N 9 = 9 := by
    have he := growing_balance v N 9 hv (by omega) (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 8) =
      v 9 + v 8 + carry v 9 + backCarry v N 9 at he
    rw [hv9, hv8, hl10, hb8, hl9, hb9] at he
    omega
  have hn10 : nextColumns v N 10 = 9 := by
    have he := growing_balance v N 10 hv (by omega) (by omega) hg
    change nextColumns v N 10 + 10 * (carry v 11 + backCarry v N 9) =
      v 10 + v 9 + carry v 10 + backCarry v N 10 at he
    rw [hv10, hv9, hl11, hb9, hl10, hb10] at he
    omega
  have hn11 : nextColumns v N 11 = 9 := by
    have he := growing_balance v N 11 hv (by omega) (by omega) hg
    change nextColumns v N 11 + 10 * (carry v 12 + backCarry v N 10) =
      v 11 + v 10 + carry v 11 + backCarry v N 11 at he
    rw [hv11, hv10, hl12, hb10, hl11, hb11] at he
    omega
  have hn12 : nextColumns v N 12 = 9 := by
    have he := growing_balance v N 12 hv (by omega) (by omega) hg
    change nextColumns v N 12 + 10 * (carry v 13 + backCarry v N 11) =
      v 12 + v 11 + carry v 12 + backCarry v N 12 at he
    rw [hv12, hv11, hl13, hb11, hl12, hb12] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]⟩

private theorem frame_A (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 13 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9])
    (hb : backCarry v N 13 = 1) :
    carry v N = 1 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9, nextColumns v N 10, nextColumns v N 11, nextColumns v N 12] = [10, 6, 9, 2, 4, 9, 12, 7, 0, 0, 0, 0, 0] := by
  have hv0 : v 0 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hv10 : v 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hv11 : v 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hp
    exact he
  have hv12 : v 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 0 := by
    change (v 0 + carry v 0) / 10 = 0
    rw [hv0, hl0]
  have hl2 : carry v 2 = 1 := by
    change (v 1 + carry v 1) / 10 = 1
    rw [hv1, hl1]
  have hl3 : carry v 3 = 1 := by
    change (v 2 + carry v 2) / 10 = 1
    rw [hv2, hl2]
  have hl4 : carry v 4 = 1 := by
    change (v 3 + carry v 3) / 10 = 1
    rw [hv3, hl3]
  have hl5 : carry v 5 = 1 := by
    change (v 4 + carry v 4) / 10 = 1
    rw [hv4, hl4]
  have hl6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    rw [hv5, hl5]
  have hl7 : carry v 7 = 1 := by
    change (v 6 + carry v 6) / 10 = 1
    rw [hv6, hl6]
  have hl8 : carry v 8 = 1 := by
    change (v 7 + carry v 7) / 10 = 1
    rw [hv7, hl7]
  have hl9 : carry v 9 = 1 := by
    change (v 8 + carry v 8) / 10 = 1
    rw [hv8, hl8]
  have hl10 : carry v 10 = 1 := by
    change (v 9 + carry v 9) / 10 = 1
    rw [hv9, hl9]
  have hl11 : carry v 11 = 1 := by
    change (v 10 + carry v 10) / 10 = 1
    rw [hv10, hl10]
  have hl12 : carry v 12 = 1 := by
    change (v 11 + carry v 11) / 10 = 1
    rw [hv11, hl11]
  have hl13 : carry v 13 = 1 := by
    change (v 12 + carry v 12) / 10 = 1
    rw [hv12, hl12]
  have hb13 : backCarry v N 13 = 1 := hb
  have hb12 : backCarry v N 12 = 1 := by
    have he := back_step v N 12 hv (by omega)
    rw [hv12, hb13] at he
    exact he
  have hb11 : backCarry v N 11 = 1 := by
    have he := back_step v N 11 hv (by omega)
    rw [hv11, hb12] at he
    exact he
  have hb10 : backCarry v N 10 = 1 := by
    have he := back_step v N 10 hv (by omega)
    rw [hv10, hb11] at he
    exact he
  have hb9 : backCarry v N 9 = 1 := by
    have he := back_step v N 9 hv (by omega)
    rw [hv9, hb10] at he
    exact he
  have hb8 : backCarry v N 8 = 1 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 1 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 1 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 1 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 1 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 1 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 1 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 1 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 1 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 10 := by
    have he := next_column_overflow_outer v N (by omega) hg
    rw [hv0, hl1] at he
    omega
  have hn1 : nextColumns v N 1 = 6 := by
    have he := growing_balance v N 1 hv (by omega) (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 0) =
      v 1 + v 0 + carry v 1 + backCarry v N 1 at he
    rw [hv1, hv0, hl2, hb0, hl1, hb1] at he
    omega
  have hn2 : nextColumns v N 2 = 9 := by
    have he := growing_balance v N 2 hv (by omega) (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 1) =
      v 2 + v 1 + carry v 2 + backCarry v N 2 at he
    rw [hv2, hv1, hl3, hb1, hl2, hb2] at he
    omega
  have hn3 : nextColumns v N 3 = 2 := by
    have he := growing_balance v N 3 hv (by omega) (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 2) =
      v 3 + v 2 + carry v 3 + backCarry v N 3 at he
    rw [hv3, hv2, hl4, hb2, hl3, hb3] at he
    omega
  have hn4 : nextColumns v N 4 = 4 := by
    have he := growing_balance v N 4 hv (by omega) (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 3) =
      v 4 + v 3 + carry v 4 + backCarry v N 4 at he
    rw [hv4, hv3, hl5, hb3, hl4, hb4] at he
    omega
  have hn5 : nextColumns v N 5 = 9 := by
    have he := growing_balance v N 5 hv (by omega) (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 4) =
      v 5 + v 4 + carry v 5 + backCarry v N 5 at he
    rw [hv5, hv4, hl6, hb4, hl5, hb5] at he
    omega
  have hn6 : nextColumns v N 6 = 12 := by
    have he := growing_balance v N 6 hv (by omega) (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 5) =
      v 6 + v 5 + carry v 6 + backCarry v N 6 at he
    rw [hv6, hv5, hl7, hb5, hl6, hb6] at he
    omega
  have hn7 : nextColumns v N 7 = 7 := by
    have he := growing_balance v N 7 hv (by omega) (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 6) =
      v 7 + v 6 + carry v 7 + backCarry v N 7 at he
    rw [hv7, hv6, hl8, hb6, hl7, hb7] at he
    omega
  have hn8 : nextColumns v N 8 = 0 := by
    have he := growing_balance v N 8 hv (by omega) (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 7) =
      v 8 + v 7 + carry v 8 + backCarry v N 8 at he
    rw [hv8, hv7, hl9, hb7, hl8, hb8] at he
    omega
  have hn9 : nextColumns v N 9 = 0 := by
    have he := growing_balance v N 9 hv (by omega) (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 8) =
      v 9 + v 8 + carry v 9 + backCarry v N 9 at he
    rw [hv9, hv8, hl10, hb8, hl9, hb9] at he
    omega
  have hn10 : nextColumns v N 10 = 0 := by
    have he := growing_balance v N 10 hv (by omega) (by omega) hg
    change nextColumns v N 10 + 10 * (carry v 11 + backCarry v N 9) =
      v 10 + v 9 + carry v 10 + backCarry v N 10 at he
    rw [hv10, hv9, hl11, hb9, hl10, hb10] at he
    omega
  have hn11 : nextColumns v N 11 = 0 := by
    have he := growing_balance v N 11 hv (by omega) (by omega) hg
    change nextColumns v N 11 + 10 * (carry v 12 + backCarry v N 10) =
      v 11 + v 10 + carry v 11 + backCarry v N 11 at he
    rw [hv11, hv10, hl12, hb10, hl11, hb11] at he
    omega
  have hn12 : nextColumns v N 12 = 0 := by
    have he := growing_balance v N 12 hv (by omega) (by omega) hg
    change nextColumns v N 12 + 10 * (carry v 13 + backCarry v N 11) =
      v 12 + v 11 + carry v 12 + backCarry v N 12 at he
    rw [hv12, hv11, hl13, hb11, hl12, hb12] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]⟩

private theorem frame_E (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 13 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12] = [10, 6, 9, 2, 4, 9, 12, 7, 0, 0, 0, 0, 0])
    (hb : backCarry v N 12 = 0) :
    carry v N = 1 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9, nextColumns v N 10, nextColumns v N 11, nextColumns v N 12] = [1, 7, 15, 11, 6, 14, 2, 10, 7, 0, 0, 0, 0] := by
  have hv0 : v 0 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hv10 : v 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hv11 : v 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hp
    exact he
  have hv12 : v 12 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 1 := by
    change (v 0 + carry v 0) / 10 = 1
    rw [hv0, hl0]
  have hl2 : carry v 2 = 0 := by
    change (v 1 + carry v 1) / 10 = 0
    rw [hv1, hl1]
  have hl3 : carry v 3 = 0 := by
    change (v 2 + carry v 2) / 10 = 0
    rw [hv2, hl2]
  have hl4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hv3, hl3]
  have hl5 : carry v 5 = 0 := by
    change (v 4 + carry v 4) / 10 = 0
    rw [hv4, hl4]
  have hl6 : carry v 6 = 0 := by
    change (v 5 + carry v 5) / 10 = 0
    rw [hv5, hl5]
  have hl7 : carry v 7 = 1 := by
    change (v 6 + carry v 6) / 10 = 1
    rw [hv6, hl6]
  have hl8 : carry v 8 = 0 := by
    change (v 7 + carry v 7) / 10 = 0
    rw [hv7, hl7]
  have hl9 : carry v 9 = 0 := by
    change (v 8 + carry v 8) / 10 = 0
    rw [hv8, hl8]
  have hl10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    rw [hv9, hl9]
  have hl11 : carry v 11 = 0 := by
    change (v 10 + carry v 10) / 10 = 0
    rw [hv10, hl10]
  have hl12 : carry v 12 = 0 := by
    change (v 11 + carry v 11) / 10 = 0
    rw [hv11, hl11]
  have hl13 : carry v 13 = 0 := by
    change (v 12 + carry v 12) / 10 = 0
    rw [hv12, hl12]
  have hb12 : backCarry v N 12 = 0 := hb
  have hb11 : backCarry v N 11 = 0 := by
    have he := back_step v N 11 hv (by omega)
    rw [hv11, hb12] at he
    exact he
  have hb10 : backCarry v N 10 = 0 := by
    have he := back_step v N 10 hv (by omega)
    rw [hv10, hb11] at he
    exact he
  have hb9 : backCarry v N 9 = 0 := by
    have he := back_step v N 9 hv (by omega)
    rw [hv9, hb10] at he
    exact he
  have hb8 : backCarry v N 8 = 0 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 0 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 1 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 1 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 0 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 0 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 0 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 0 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 1 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 1 := by
    have he := next_column_overflow_outer v N (by omega) hg
    rw [hv0, hl1] at he
    omega
  have hn1 : nextColumns v N 1 = 7 := by
    have he := growing_balance v N 1 hv (by omega) (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 0) =
      v 1 + v 0 + carry v 1 + backCarry v N 1 at he
    rw [hv1, hv0, hl2, hb0, hl1, hb1] at he
    omega
  have hn2 : nextColumns v N 2 = 15 := by
    have he := growing_balance v N 2 hv (by omega) (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 1) =
      v 2 + v 1 + carry v 2 + backCarry v N 2 at he
    rw [hv2, hv1, hl3, hb1, hl2, hb2] at he
    omega
  have hn3 : nextColumns v N 3 = 11 := by
    have he := growing_balance v N 3 hv (by omega) (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 2) =
      v 3 + v 2 + carry v 3 + backCarry v N 3 at he
    rw [hv3, hv2, hl4, hb2, hl3, hb3] at he
    omega
  have hn4 : nextColumns v N 4 = 6 := by
    have he := growing_balance v N 4 hv (by omega) (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 3) =
      v 4 + v 3 + carry v 4 + backCarry v N 4 at he
    rw [hv4, hv3, hl5, hb3, hl4, hb4] at he
    omega
  have hn5 : nextColumns v N 5 = 14 := by
    have he := growing_balance v N 5 hv (by omega) (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 4) =
      v 5 + v 4 + carry v 5 + backCarry v N 5 at he
    rw [hv5, hv4, hl6, hb4, hl5, hb5] at he
    omega
  have hn6 : nextColumns v N 6 = 2 := by
    have he := growing_balance v N 6 hv (by omega) (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 5) =
      v 6 + v 5 + carry v 6 + backCarry v N 6 at he
    rw [hv6, hv5, hl7, hb5, hl6, hb6] at he
    omega
  have hn7 : nextColumns v N 7 = 10 := by
    have he := growing_balance v N 7 hv (by omega) (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 6) =
      v 7 + v 6 + carry v 7 + backCarry v N 7 at he
    rw [hv7, hv6, hl8, hb6, hl7, hb7] at he
    omega
  have hn8 : nextColumns v N 8 = 7 := by
    have he := growing_balance v N 8 hv (by omega) (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 7) =
      v 8 + v 7 + carry v 8 + backCarry v N 8 at he
    rw [hv8, hv7, hl9, hb7, hl8, hb8] at he
    omega
  have hn9 : nextColumns v N 9 = 0 := by
    have he := growing_balance v N 9 hv (by omega) (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 8) =
      v 9 + v 8 + carry v 9 + backCarry v N 9 at he
    rw [hv9, hv8, hl10, hb8, hl9, hb9] at he
    omega
  have hn10 : nextColumns v N 10 = 0 := by
    have he := growing_balance v N 10 hv (by omega) (by omega) hg
    change nextColumns v N 10 + 10 * (carry v 11 + backCarry v N 9) =
      v 10 + v 9 + carry v 10 + backCarry v N 10 at he
    rw [hv10, hv9, hl11, hb9, hl10, hb10] at he
    omega
  have hn11 : nextColumns v N 11 = 0 := by
    have he := growing_balance v N 11 hv (by omega) (by omega) hg
    change nextColumns v N 11 + 10 * (carry v 12 + backCarry v N 10) =
      v 11 + v 10 + carry v 11 + backCarry v N 11 at he
    rw [hv11, hv10, hl12, hb10, hl11, hb11] at he
    omega
  have hn12 : nextColumns v N 12 = 0 := by
    have he := growing_balance v N 12 hv (by omega) (by omega) hg
    change nextColumns v N 12 + 10 * (carry v 13 + backCarry v N 11) =
      v 12 + v 11 + carry v 12 + backCarry v N 12 at he
    rw [hv12, hv11, hl13, hb11, hl12, hb12] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]⟩

private theorem frame_D (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 13 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12] = [1, 7, 15, 11, 6, 14, 2, 10, 7, 0, 0, 0, 0])
    (hb : backCarry v N 12 = 0) :
    carry v N = 0 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9, nextColumns v N 10, nextColumns v N 11] = [2, 15, 11, 3, 14, 8, 6, 0, 15, 0, 0, 0] := by
  have hv0 : v 0 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hv10 : v 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hv11 : v 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hp
    exact he
  have hv12 : v 12 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 0 := by
    change (v 0 + carry v 0) / 10 = 0
    rw [hv0, hl0]
  have hl2 : carry v 2 = 0 := by
    change (v 1 + carry v 1) / 10 = 0
    rw [hv1, hl1]
  have hl3 : carry v 3 = 1 := by
    change (v 2 + carry v 2) / 10 = 1
    rw [hv2, hl2]
  have hl4 : carry v 4 = 1 := by
    change (v 3 + carry v 3) / 10 = 1
    rw [hv3, hl3]
  have hl5 : carry v 5 = 0 := by
    change (v 4 + carry v 4) / 10 = 0
    rw [hv4, hl4]
  have hl6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    rw [hv5, hl5]
  have hl7 : carry v 7 = 0 := by
    change (v 6 + carry v 6) / 10 = 0
    rw [hv6, hl6]
  have hl8 : carry v 8 = 1 := by
    change (v 7 + carry v 7) / 10 = 1
    rw [hv7, hl7]
  have hl9 : carry v 9 = 0 := by
    change (v 8 + carry v 8) / 10 = 0
    rw [hv8, hl8]
  have hl10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    rw [hv9, hl9]
  have hl11 : carry v 11 = 0 := by
    change (v 10 + carry v 10) / 10 = 0
    rw [hv10, hl10]
  have hl12 : carry v 12 = 0 := by
    change (v 11 + carry v 11) / 10 = 0
    rw [hv11, hl11]
  have hl13 : carry v 13 = 0 := by
    change (v 12 + carry v 12) / 10 = 0
    rw [hv12, hl12]
  have hb12 : backCarry v N 12 = 0 := hb
  have hb11 : backCarry v N 11 = 0 := by
    have he := back_step v N 11 hv (by omega)
    rw [hv11, hb12] at he
    exact he
  have hb10 : backCarry v N 10 = 0 := by
    have he := back_step v N 10 hv (by omega)
    rw [hv10, hb11] at he
    exact he
  have hb9 : backCarry v N 9 = 0 := by
    have he := back_step v N 9 hv (by omega)
    rw [hv9, hb10] at he
    exact he
  have hb8 : backCarry v N 8 = 0 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 1 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 0 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 1 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 0 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 1 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 1 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 0 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 0 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 2 := by
    have he := nongrowing_balance v N 0 hv (by omega) hg
    change nextColumns v N 0 + 10 * (carry v 1 + backCarry v N 0) =
      2 * v 0 + carry v 0 + backCarry v N 1 at he
    rw [hv0, hl1, hb0, hl0, hb1] at he
    omega
  have hn1 : nextColumns v N 1 = 15 := by
    have he := nongrowing_balance v N 1 hv (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 1) =
      2 * v 1 + carry v 1 + backCarry v N 2 at he
    rw [hv1, hl2, hb1, hl1, hb2] at he
    omega
  have hn2 : nextColumns v N 2 = 11 := by
    have he := nongrowing_balance v N 2 hv (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 2) =
      2 * v 2 + carry v 2 + backCarry v N 3 at he
    rw [hv2, hl3, hb2, hl2, hb3] at he
    omega
  have hn3 : nextColumns v N 3 = 3 := by
    have he := nongrowing_balance v N 3 hv (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 3) =
      2 * v 3 + carry v 3 + backCarry v N 4 at he
    rw [hv3, hl4, hb3, hl3, hb4] at he
    omega
  have hn4 : nextColumns v N 4 = 14 := by
    have he := nongrowing_balance v N 4 hv (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 4) =
      2 * v 4 + carry v 4 + backCarry v N 5 at he
    rw [hv4, hl5, hb4, hl4, hb5] at he
    omega
  have hn5 : nextColumns v N 5 = 8 := by
    have he := nongrowing_balance v N 5 hv (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 5) =
      2 * v 5 + carry v 5 + backCarry v N 6 at he
    rw [hv5, hl6, hb5, hl5, hb6] at he
    omega
  have hn6 : nextColumns v N 6 = 6 := by
    have he := nongrowing_balance v N 6 hv (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 6) =
      2 * v 6 + carry v 6 + backCarry v N 7 at he
    rw [hv6, hl7, hb6, hl6, hb7] at he
    omega
  have hn7 : nextColumns v N 7 = 0 := by
    have he := nongrowing_balance v N 7 hv (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 7) =
      2 * v 7 + carry v 7 + backCarry v N 8 at he
    rw [hv7, hl8, hb7, hl7, hb8] at he
    omega
  have hn8 : nextColumns v N 8 = 15 := by
    have he := nongrowing_balance v N 8 hv (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 8) =
      2 * v 8 + carry v 8 + backCarry v N 9 at he
    rw [hv8, hl9, hb8, hl8, hb9] at he
    omega
  have hn9 : nextColumns v N 9 = 0 := by
    have he := nongrowing_balance v N 9 hv (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 9) =
      2 * v 9 + carry v 9 + backCarry v N 10 at he
    rw [hv9, hl10, hb9, hl9, hb10] at he
    omega
  have hn10 : nextColumns v N 10 = 0 := by
    have he := nongrowing_balance v N 10 hv (by omega) hg
    change nextColumns v N 10 + 10 * (carry v 11 + backCarry v N 10) =
      2 * v 10 + carry v 10 + backCarry v N 11 at he
    rw [hv10, hl11, hb10, hl10, hb11] at he
    omega
  have hn11 : nextColumns v N 11 = 0 := by
    have he := nongrowing_balance v N 11 hv (by omega) hg
    change nextColumns v N 11 + 10 * (carry v 12 + backCarry v N 11) =
      2 * v 11 + carry v 11 + backCarry v N 12 at he
    rw [hv11, hl12, hb11, hl11, hb12] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11]⟩

private theorem frame_U (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 12 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11] = [2, 15, 11, 3, 14, 8, 6, 0, 15, 0, 0, 0])
    (hb : backCarry v N 11 = 0) :
    carry v N = 0 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9, nextColumns v N 10] = [5, 11, 3, 8, 8, 17, 12, 1, 10, 1, 0] := by
  have hv0 : v 0 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hv10 : v 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hv11 : v 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 0 := by
    change (v 0 + carry v 0) / 10 = 0
    rw [hv0, hl0]
  have hl2 : carry v 2 = 1 := by
    change (v 1 + carry v 1) / 10 = 1
    rw [hv1, hl1]
  have hl3 : carry v 3 = 1 := by
    change (v 2 + carry v 2) / 10 = 1
    rw [hv2, hl2]
  have hl4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hv3, hl3]
  have hl5 : carry v 5 = 1 := by
    change (v 4 + carry v 4) / 10 = 1
    rw [hv4, hl4]
  have hl6 : carry v 6 = 0 := by
    change (v 5 + carry v 5) / 10 = 0
    rw [hv5, hl5]
  have hl7 : carry v 7 = 0 := by
    change (v 6 + carry v 6) / 10 = 0
    rw [hv6, hl6]
  have hl8 : carry v 8 = 0 := by
    change (v 7 + carry v 7) / 10 = 0
    rw [hv7, hl7]
  have hl9 : carry v 9 = 1 := by
    change (v 8 + carry v 8) / 10 = 1
    rw [hv8, hl8]
  have hl10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    rw [hv9, hl9]
  have hl11 : carry v 11 = 0 := by
    change (v 10 + carry v 10) / 10 = 0
    rw [hv10, hl10]
  have hl12 : carry v 12 = 0 := by
    change (v 11 + carry v 11) / 10 = 0
    rw [hv11, hl11]
  have hb11 : backCarry v N 11 = 0 := hb
  have hb10 : backCarry v N 10 = 0 := by
    have he := back_step v N 10 hv (by omega)
    rw [hv10, hb11] at he
    exact he
  have hb9 : backCarry v N 9 = 0 := by
    have he := back_step v N 9 hv (by omega)
    rw [hv9, hb10] at he
    exact he
  have hb8 : backCarry v N 8 = 1 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 0 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 0 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 0 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 1 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 0 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 1 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 1 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 0 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 5 := by
    have he := nongrowing_balance v N 0 hv (by omega) hg
    change nextColumns v N 0 + 10 * (carry v 1 + backCarry v N 0) =
      2 * v 0 + carry v 0 + backCarry v N 1 at he
    rw [hv0, hl1, hb0, hl0, hb1] at he
    omega
  have hn1 : nextColumns v N 1 = 11 := by
    have he := nongrowing_balance v N 1 hv (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 1) =
      2 * v 1 + carry v 1 + backCarry v N 2 at he
    rw [hv1, hl2, hb1, hl1, hb2] at he
    omega
  have hn2 : nextColumns v N 2 = 3 := by
    have he := nongrowing_balance v N 2 hv (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 2) =
      2 * v 2 + carry v 2 + backCarry v N 3 at he
    rw [hv2, hl3, hb2, hl2, hb3] at he
    omega
  have hn3 : nextColumns v N 3 = 8 := by
    have he := nongrowing_balance v N 3 hv (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 3) =
      2 * v 3 + carry v 3 + backCarry v N 4 at he
    rw [hv3, hl4, hb3, hl3, hb4] at he
    omega
  have hn4 : nextColumns v N 4 = 8 := by
    have he := nongrowing_balance v N 4 hv (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 4) =
      2 * v 4 + carry v 4 + backCarry v N 5 at he
    rw [hv4, hl5, hb4, hl4, hb5] at he
    omega
  have hn5 : nextColumns v N 5 = 17 := by
    have he := nongrowing_balance v N 5 hv (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 5) =
      2 * v 5 + carry v 5 + backCarry v N 6 at he
    rw [hv5, hl6, hb5, hl5, hb6] at he
    omega
  have hn6 : nextColumns v N 6 = 12 := by
    have he := nongrowing_balance v N 6 hv (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 6) =
      2 * v 6 + carry v 6 + backCarry v N 7 at he
    rw [hv6, hl7, hb6, hl6, hb7] at he
    omega
  have hn7 : nextColumns v N 7 = 1 := by
    have he := nongrowing_balance v N 7 hv (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 7) =
      2 * v 7 + carry v 7 + backCarry v N 8 at he
    rw [hv7, hl8, hb7, hl7, hb8] at he
    omega
  have hn8 : nextColumns v N 8 = 10 := by
    have he := nongrowing_balance v N 8 hv (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 8) =
      2 * v 8 + carry v 8 + backCarry v N 9 at he
    rw [hv8, hl9, hb8, hl8, hb9] at he
    omega
  have hn9 : nextColumns v N 9 = 1 := by
    have he := nongrowing_balance v N 9 hv (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 9) =
      2 * v 9 + carry v 9 + backCarry v N 10 at he
    rw [hv9, hl10, hb9, hl9, hb10] at he
    omega
  have hn10 : nextColumns v N 10 = 0 := by
    have he := nongrowing_balance v N 10 hv (by omega) hg
    change nextColumns v N 10 + 10 * (carry v 11 + backCarry v N 10) =
      2 * v 10 + carry v 10 + backCarry v N 11 at he
    rw [hv10, hl11, hb10, hl10, hb11] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10]⟩

private theorem frame_R (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 11 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10] = [5, 11, 3, 8, 8, 17, 12, 1, 10, 1, 0])
    (hb : backCarry v N 10 = 0) :
    carry v N = 0 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9] = [11, 2, 7, 16, 17, 15, 5, 4, 0, 3] := by
  have hv0 : v 0 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 12 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 10 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 1 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hv10 : v 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 0 := by
    change (v 0 + carry v 0) / 10 = 0
    rw [hv0, hl0]
  have hl2 : carry v 2 = 1 := by
    change (v 1 + carry v 1) / 10 = 1
    rw [hv1, hl1]
  have hl3 : carry v 3 = 0 := by
    change (v 2 + carry v 2) / 10 = 0
    rw [hv2, hl2]
  have hl4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hv3, hl3]
  have hl5 : carry v 5 = 0 := by
    change (v 4 + carry v 4) / 10 = 0
    rw [hv4, hl4]
  have hl6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    rw [hv5, hl5]
  have hl7 : carry v 7 = 1 := by
    change (v 6 + carry v 6) / 10 = 1
    rw [hv6, hl6]
  have hl8 : carry v 8 = 0 := by
    change (v 7 + carry v 7) / 10 = 0
    rw [hv7, hl7]
  have hl9 : carry v 9 = 1 := by
    change (v 8 + carry v 8) / 10 = 1
    rw [hv8, hl8]
  have hl10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    rw [hv9, hl9]
  have hl11 : carry v 11 = 0 := by
    change (v 10 + carry v 10) / 10 = 0
    rw [hv10, hl10]
  have hb10 : backCarry v N 10 = 0 := hb
  have hb9 : backCarry v N 9 = 0 := by
    have he := back_step v N 9 hv (by omega)
    rw [hv9, hb10] at he
    exact he
  have hb8 : backCarry v N 8 = 1 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 0 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 1 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 1 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 0 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 0 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 0 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 1 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 0 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 11 := by
    have he := nongrowing_balance v N 0 hv (by omega) hg
    change nextColumns v N 0 + 10 * (carry v 1 + backCarry v N 0) =
      2 * v 0 + carry v 0 + backCarry v N 1 at he
    rw [hv0, hl1, hb0, hl0, hb1] at he
    omega
  have hn1 : nextColumns v N 1 = 2 := by
    have he := nongrowing_balance v N 1 hv (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 1) =
      2 * v 1 + carry v 1 + backCarry v N 2 at he
    rw [hv1, hl2, hb1, hl1, hb2] at he
    omega
  have hn2 : nextColumns v N 2 = 7 := by
    have he := nongrowing_balance v N 2 hv (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 2) =
      2 * v 2 + carry v 2 + backCarry v N 3 at he
    rw [hv2, hl3, hb2, hl2, hb3] at he
    omega
  have hn3 : nextColumns v N 3 = 16 := by
    have he := nongrowing_balance v N 3 hv (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 3) =
      2 * v 3 + carry v 3 + backCarry v N 4 at he
    rw [hv3, hl4, hb3, hl3, hb4] at he
    omega
  have hn4 : nextColumns v N 4 = 17 := by
    have he := nongrowing_balance v N 4 hv (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 4) =
      2 * v 4 + carry v 4 + backCarry v N 5 at he
    rw [hv4, hl5, hb4, hl4, hb5] at he
    omega
  have hn5 : nextColumns v N 5 = 15 := by
    have he := nongrowing_balance v N 5 hv (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 5) =
      2 * v 5 + carry v 5 + backCarry v N 6 at he
    rw [hv5, hl6, hb5, hl5, hb6] at he
    omega
  have hn6 : nextColumns v N 6 = 5 := by
    have he := nongrowing_balance v N 6 hv (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 6) =
      2 * v 6 + carry v 6 + backCarry v N 7 at he
    rw [hv6, hl7, hb6, hl6, hb7] at he
    omega
  have hn7 : nextColumns v N 7 = 4 := by
    have he := nongrowing_balance v N 7 hv (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 7) =
      2 * v 7 + carry v 7 + backCarry v N 8 at he
    rw [hv7, hl8, hb7, hl7, hb8] at he
    omega
  have hn8 : nextColumns v N 8 = 0 := by
    have he := nongrowing_balance v N 8 hv (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 8) =
      2 * v 8 + carry v 8 + backCarry v N 9 at he
    rw [hv8, hl9, hb8, hl8, hb9] at he
    omega
  have hn9 : nextColumns v N 9 = 3 := by
    have he := nongrowing_balance v N 9 hv (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 9) =
      2 * v 9 + carry v 9 + backCarry v N 10 at he
    rw [hv9, hl10, hb9, hl9, hb10] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]⟩

private theorem frame_Q (v : Nat → Nat) (N : Nat)
    (hv : Admissible N v) (hRoom : 10 ≤ N)
    (hp : [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] = [11, 2, 7, 16, 17, 15, 5, 4, 0, 3])
    (hb : backCarry v N 9 = 0) :
    carry v N = 1 ∧ [nextColumns v N 0, nextColumns v N 1, nextColumns v N 2, nextColumns v N 3, nextColumns v N 4, nextColumns v N 5, nextColumns v N 6, nextColumns v N 7, nextColumns v N 8, nextColumns v N 9] = [2, 4, 9, 14, 15, 14, 11, 9, 4, 3] := by
  have hv0 : v 0 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hv1 : v 1 = 2 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hp
    exact he
  have hv2 : v 2 = 7 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hp
    exact he
  have hv3 : v 3 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hp
    exact he
  have hv4 : v 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hp
    exact he
  have hv5 : v 5 = 15 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hp
    exact he
  have hv6 : v 6 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hv7 : v 7 = 4 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hv8 : v 8 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hv9 : v 9 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hl0 : carry v 0 = 0 := rfl
  have hl1 : carry v 1 = 1 := by
    change (v 0 + carry v 0) / 10 = 1
    rw [hv0, hl0]
  have hl2 : carry v 2 = 0 := by
    change (v 1 + carry v 1) / 10 = 0
    rw [hv1, hl1]
  have hl3 : carry v 3 = 0 := by
    change (v 2 + carry v 2) / 10 = 0
    rw [hv2, hl2]
  have hl4 : carry v 4 = 1 := by
    change (v 3 + carry v 3) / 10 = 1
    rw [hv3, hl3]
  have hl5 : carry v 5 = 1 := by
    change (v 4 + carry v 4) / 10 = 1
    rw [hv4, hl4]
  have hl6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    rw [hv5, hl5]
  have hl7 : carry v 7 = 0 := by
    change (v 6 + carry v 6) / 10 = 0
    rw [hv6, hl6]
  have hl8 : carry v 8 = 0 := by
    change (v 7 + carry v 7) / 10 = 0
    rw [hv7, hl7]
  have hl9 : carry v 9 = 0 := by
    change (v 8 + carry v 8) / 10 = 0
    rw [hv8, hl8]
  have hl10 : carry v 10 = 0 := by
    change (v 9 + carry v 9) / 10 = 0
    rw [hv9, hl9]
  have hb9 : backCarry v N 9 = 0 := hb
  have hb8 : backCarry v N 8 = 0 := by
    have he := back_step v N 8 hv (by omega)
    rw [hv8, hb9] at he
    exact he
  have hb7 : backCarry v N 7 = 0 := by
    have he := back_step v N 7 hv (by omega)
    rw [hv7, hb8] at he
    exact he
  have hb6 : backCarry v N 6 = 0 := by
    have he := back_step v N 6 hv (by omega)
    rw [hv6, hb7] at he
    exact he
  have hb5 : backCarry v N 5 = 1 := by
    have he := back_step v N 5 hv (by omega)
    rw [hv5, hb6] at he
    exact he
  have hb4 : backCarry v N 4 = 1 := by
    have he := back_step v N 4 hv (by omega)
    rw [hv4, hb5] at he
    exact he
  have hb3 : backCarry v N 3 = 1 := by
    have he := back_step v N 3 hv (by omega)
    rw [hv3, hb4] at he
    exact he
  have hb2 : backCarry v N 2 = 0 := by
    have he := back_step v N 2 hv (by omega)
    rw [hv2, hb3] at he
    exact he
  have hb1 : backCarry v N 1 = 0 := by
    have he := back_step v N 1 hv (by omega)
    rw [hv1, hb2] at he
    exact he
  have hb0 : backCarry v N 0 = 1 := by
    have he := back_step v N 0 hv (by omega)
    rw [hv0, hb1] at he
    exact he
  have hg : carry v N = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns v N 0 = 2 := by
    have he := next_column_overflow_outer v N (by omega) hg
    rw [hv0, hl1] at he
    omega
  have hn1 : nextColumns v N 1 = 4 := by
    have he := growing_balance v N 1 hv (by omega) (by omega) hg
    change nextColumns v N 1 + 10 * (carry v 2 + backCarry v N 0) =
      v 1 + v 0 + carry v 1 + backCarry v N 1 at he
    rw [hv1, hv0, hl2, hb0, hl1, hb1] at he
    omega
  have hn2 : nextColumns v N 2 = 9 := by
    have he := growing_balance v N 2 hv (by omega) (by omega) hg
    change nextColumns v N 2 + 10 * (carry v 3 + backCarry v N 1) =
      v 2 + v 1 + carry v 2 + backCarry v N 2 at he
    rw [hv2, hv1, hl3, hb1, hl2, hb2] at he
    omega
  have hn3 : nextColumns v N 3 = 14 := by
    have he := growing_balance v N 3 hv (by omega) (by omega) hg
    change nextColumns v N 3 + 10 * (carry v 4 + backCarry v N 2) =
      v 3 + v 2 + carry v 3 + backCarry v N 3 at he
    rw [hv3, hv2, hl4, hb2, hl3, hb3] at he
    omega
  have hn4 : nextColumns v N 4 = 15 := by
    have he := growing_balance v N 4 hv (by omega) (by omega) hg
    change nextColumns v N 4 + 10 * (carry v 5 + backCarry v N 3) =
      v 4 + v 3 + carry v 4 + backCarry v N 4 at he
    rw [hv4, hv3, hl5, hb3, hl4, hb4] at he
    omega
  have hn5 : nextColumns v N 5 = 14 := by
    have he := growing_balance v N 5 hv (by omega) (by omega) hg
    change nextColumns v N 5 + 10 * (carry v 6 + backCarry v N 4) =
      v 5 + v 4 + carry v 5 + backCarry v N 5 at he
    rw [hv5, hv4, hl6, hb4, hl5, hb5] at he
    omega
  have hn6 : nextColumns v N 6 = 11 := by
    have he := growing_balance v N 6 hv (by omega) (by omega) hg
    change nextColumns v N 6 + 10 * (carry v 7 + backCarry v N 5) =
      v 6 + v 5 + carry v 6 + backCarry v N 6 at he
    rw [hv6, hv5, hl7, hb5, hl6, hb6] at he
    omega
  have hn7 : nextColumns v N 7 = 9 := by
    have he := growing_balance v N 7 hv (by omega) (by omega) hg
    change nextColumns v N 7 + 10 * (carry v 8 + backCarry v N 6) =
      v 7 + v 6 + carry v 7 + backCarry v N 7 at he
    rw [hv7, hv6, hl8, hb6, hl7, hb7] at he
    omega
  have hn8 : nextColumns v N 8 = 4 := by
    have he := growing_balance v N 8 hv (by omega) (by omega) hg
    change nextColumns v N 8 + 10 * (carry v 9 + backCarry v N 7) =
      v 8 + v 7 + carry v 8 + backCarry v N 8 at he
    rw [hv8, hv7, hl9, hb7, hl8, hb8] at he
    omega
  have hn9 : nextColumns v N 9 = 3 := by
    have he := growing_balance v N 9 hv (by omega) (by omega) hg
    change nextColumns v N 9 + 10 * (carry v 10 + backCarry v N 8) =
      v 9 + v 8 + carry v 9 + backCarry v N 9 at he
    rw [hv9, hv8, hl10, hb8, hl9, hb9] at he
    omega
  exact ⟨hg, by rw [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]⟩

theorem six_back_one_a_back_one_forces_ninth_three
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hRoom : 13 ≤ L)
    (hPrefix : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] = [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hFBack : backCarry f L 6 = 1)
    (hABack : backCarry (nextColumns f L) (L + 1) 7 = 1) :
    (iterPairs f L 6).1 = L + 3 ∧
    Admissible (L + 3) (iterPairs f L 6).2 ∧
    [(iterPairs f L 6).2 0, (iterPairs f L 6).2 1, (iterPairs f L 6).2 2, (iterPairs f L 6).2 3, (iterPairs f L 6).2 4, (iterPairs f L 6).2 5] = [11, 2, 7, 16, 17, 15] ∧
    (iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 9 = 3 := by
  let a := nextColumns f L
  let e := nextColumns a (L + 1)
  let d := nextColumns e (L + 2)
  let u := nextColumns d (L + 3)
  let r := nextColumns u (L + 3)
  let q := nextColumns r (L + 3)
  let s := nextColumns q (L + 3)
  have hFBack6 : backCarry f (L) 6 = 1 := hFBack
  have hFNine6 : f 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hFBack7 : backCarry f (L) 7 = 1 := by
    have he := back_step f (L) 6 hf (by omega)
    have hb := back_bit f (L) 7 hf
    rw [hFNine6, hFBack6] at he
    omega
  have hFNine7 : f 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hFBack8 : backCarry f (L) 8 = 1 := by
    have he := back_step f (L) 7 hf (by omega)
    have hb := back_bit f (L) 8 hf
    rw [hFNine7, hFBack7] at he
    omega
  have hFNine8 : f 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hFBack9 : backCarry f (L) 9 = 1 := by
    have he := back_step f (L) 8 hf (by omega)
    have hb := back_bit f (L) 9 hf
    rw [hFNine8, hFBack8] at he
    omega
  have hFNine9 : f 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hFBack10 : backCarry f (L) 10 = 1 := by
    have he := back_step f (L) 9 hf (by omega)
    have hb := back_bit f (L) 10 hf
    rw [hFNine9, hFBack9] at he
    omega
  have hFNine10 : f 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hFBack11 : backCarry f (L) 11 = 1 := by
    have he := back_step f (L) 10 hf (by omega)
    have hb := back_bit f (L) 11 hf
    rw [hFNine10, hFBack10] at he
    omega
  have hFNine11 : f 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hFBack12 : backCarry f (L) 12 = 1 := by
    have he := back_step f (L) 11 hf (by omega)
    have hb := back_bit f (L) 12 hf
    rw [hFNine11, hFBack11] at he
    omega
  have hFNine12 : f 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hFBack13 : backCarry f (L) 13 = 1 := by
    have he := back_step f (L) 12 hf (by omega)
    have hb := back_bit f (L) 13 hf
    rw [hFNine12, hFBack12] at he
    omega
  obtain ⟨hFGrow, hAPrefix⟩ :=
    frame_F f (L) hf (by omega) hPrefix hFBack13
  change [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9] at hAPrefix
  have hwF : nextWidth f (L) = L + 1 := by
    simp only [nextWidth, hFGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmA : Admissible (L + 1) a := by
    have he := NormalizationBridge.admissible_next f (L) hf
    rw [hwF] at he
    exact he
  have hABack7 : backCarry a (L + 1) 7 = 1 := hABack
  have hANine7 : a 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hAPrefix
    exact he
  have hABack8 : backCarry a (L + 1) 8 = 1 := by
    have he := back_step a (L + 1) 7 hAdmA (by omega)
    have hb := back_bit a (L + 1) 8 hAdmA
    rw [hANine7, hABack7] at he
    omega
  have hANine8 : a 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hAPrefix
    exact he
  have hABack9 : backCarry a (L + 1) 9 = 1 := by
    have he := back_step a (L + 1) 8 hAdmA (by omega)
    have hb := back_bit a (L + 1) 9 hAdmA
    rw [hANine8, hABack8] at he
    omega
  have hANine9 : a 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hAPrefix
    exact he
  have hABack10 : backCarry a (L + 1) 10 = 1 := by
    have he := back_step a (L + 1) 9 hAdmA (by omega)
    have hb := back_bit a (L + 1) 10 hAdmA
    rw [hANine9, hABack9] at he
    omega
  have hANine10 : a 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hAPrefix
    exact he
  have hABack11 : backCarry a (L + 1) 11 = 1 := by
    have he := back_step a (L + 1) 10 hAdmA (by omega)
    have hb := back_bit a (L + 1) 11 hAdmA
    rw [hANine10, hABack10] at he
    omega
  have hANine11 : a 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hAPrefix
    exact he
  have hABack12 : backCarry a (L + 1) 12 = 1 := by
    have he := back_step a (L + 1) 11 hAdmA (by omega)
    have hb := back_bit a (L + 1) 12 hAdmA
    rw [hANine11, hABack11] at he
    omega
  have hANine12 : a 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hAPrefix
    exact he
  have hABack13 : backCarry a (L + 1) 13 = 1 := by
    have he := back_step a (L + 1) 12 hAdmA (by omega)
    have hb := back_bit a (L + 1) 13 hAdmA
    rw [hANine12, hABack12] at he
    omega
  obtain ⟨hAGrow, hEPrefix⟩ :=
    frame_A a (L + 1) hAdmA (by omega) hAPrefix hABack13
  change [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12] = [10, 6, 9, 2, 4, 9, 12, 7, 0, 0, 0, 0, 0] at hEPrefix
  have hwA : nextWidth a (L + 1) = L + 2 := by
    simp only [nextWidth, hAGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmE : Admissible (L + 2) e := by
    have he := NormalizationBridge.admissible_next a (L + 1) hAdmA
    rw [hwA] at he
    exact he
  have hESeedValue : e 12 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hEPrefix
    exact he
  have hEBack12 : backCarry e (L + 2) 12 = 0 :=
    back_small e (L + 2) 12 hAdmE (by omega) (by omega)
  obtain ⟨hEGrow, hDPrefix⟩ :=
    frame_E e (L + 2) hAdmE (by omega) hEPrefix hEBack12
  change [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8, d 9, d 10, d 11, d 12] = [1, 7, 15, 11, 6, 14, 2, 10, 7, 0, 0, 0, 0] at hDPrefix
  have hwE : nextWidth e (L + 2) = L + 3 := by
    simp only [nextWidth, hEGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmD : Admissible (L + 3) d := by
    have he := NormalizationBridge.admissible_next e (L + 2) hAdmE
    rw [hwE] at he
    exact he
  have hDSeedValue : d 12 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hDPrefix
    exact he
  have hDBack12 : backCarry d (L + 3) 12 = 0 :=
    back_small d (L + 3) 12 hAdmD (by omega) (by omega)
  obtain ⟨hDGrow, hUPrefix⟩ :=
    frame_D d (L + 3) hAdmD (by omega) hDPrefix hDBack12
  change [u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8, u 9, u 10, u 11] = [2, 15, 11, 3, 14, 8, 6, 0, 15, 0, 0, 0] at hUPrefix
  have hwD : nextWidth d (L + 3) = L + 3 := by
    simp only [nextWidth, hDGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmU : Admissible (L + 3) u := by
    have he := NormalizationBridge.admissible_next d (L + 3) hAdmD
    rw [hwD] at he
    exact he
  have hUSeedValue : u 11 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hUPrefix
    exact he
  have hUBack11 : backCarry u (L + 3) 11 = 0 :=
    back_small u (L + 3) 11 hAdmU (by omega) (by omega)
  obtain ⟨hUGrow, hRPrefix⟩ :=
    frame_U u (L + 3) hAdmU (by omega) hUPrefix hUBack11
  change [r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10] = [5, 11, 3, 8, 8, 17, 12, 1, 10, 1, 0] at hRPrefix
  have hwU : nextWidth u (L + 3) = L + 3 := by
    simp only [nextWidth, hUGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmR : Admissible (L + 3) r := by
    have he := NormalizationBridge.admissible_next u (L + 3) hAdmU
    rw [hwU] at he
    exact he
  have hRSeedValue : r 10 = 0 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hRPrefix
    exact he
  have hRBack10 : backCarry r (L + 3) 10 = 0 :=
    back_small r (L + 3) 10 hAdmR (by omega) (by omega)
  obtain ⟨hRGrow, hQPrefix⟩ :=
    frame_R r (L + 3) hAdmR (by omega) hRPrefix hRBack10
  change [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9] = [11, 2, 7, 16, 17, 15, 5, 4, 0, 3] at hQPrefix
  have hwR : nextWidth r (L + 3) = L + 3 := by
    simp only [nextWidth, hRGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmQ : Admissible (L + 3) q := by
    have he := NormalizationBridge.admissible_next r (L + 3) hAdmR
    rw [hwR] at he
    exact he
  have hQSeedValue : q 9 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hQPrefix
    exact he
  have hQBack9 : backCarry q (L + 3) 9 = 0 :=
    back_small q (L + 3) 9 hAdmQ (by omega) (by omega)
  obtain ⟨hQGrow, hSPrefix⟩ :=
    frame_Q q (L + 3) hAdmQ (by omega) hQPrefix hQBack9
  change [s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9] = [2, 4, 9, 14, 15, 14, 11, 9, 4, 3] at hSPrefix
  have hwQ : nextWidth q (L + 3) = L + 4 := by
    simp only [nextWidth, hQGrow, Nat.one_ne_zero, if_true, if_false] <;> omega
  have hAdmS : Admissible (L + 4) s := by
    have he := NormalizationBridge.admissible_next q (L + 3) hAdmQ
    rw [hwQ] at he
    exact he
  have hSameQ : iterPairs f L 6 = (L + 3, q) := by
    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR]
  have hSameS : iterPairs f L 7 = (L + 4, s) := by
    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]
  have hS9 : s 9 = 3 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hSPrefix
    exact he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameQ
  · rw [hSameQ]
    exact hAdmQ
  · rw [hSameQ]
    exact congrArg (fun xs : List Nat => xs.take 6) hQPrefix
  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSameS
  · exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 9) hSameS).trans hS9

#print axioms six_back_one_a_back_one_forces_ninth_three
end P196.Direct196Nongrowth.GroupThreeBackOneAOneFuture
