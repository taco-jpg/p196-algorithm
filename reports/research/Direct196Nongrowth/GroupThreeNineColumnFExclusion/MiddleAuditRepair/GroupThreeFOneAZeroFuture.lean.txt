import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.GroupThreeUNineFuture

namespace P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem back_nine_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hNine : q i = 9) :
    backCarry q L i = backCarry q L (i + 1) := by
  have hBit := back_bit q L (i + 1) ha
  rw [back_step q L i ha hi, hNine]
  omega

private theorem back_nines (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hab : a ≤ b) (hb : b < L)
    (hNine : ∀ i, a ≤ i → i < b → q i = 9) :
    ∀ i, a ≤ i → i ≤ b → backCarry q L i = backCarry q L b := by
  have hInd : ∀ d, d ≤ b - a →
      backCarry q L (b - d) = backCarry q L b := by
    intro d
    induction d with
    | zero => intro _; simp only [Nat.sub_zero]
    | succ d ih =>
      intro hd
      have hs := back_nine_step q L (b - (d + 1)) ha (by omega)
        (hNine (b - (d + 1)) (by omega) (by omega))
      have hind : b - (d + 1) + 1 = b - d := by omega
      rw [hind] at hs
      exact hs.trans (ih (by omega))
  intro i hia hib
  have hind : b - (b - i) = i := by omega
  simpa only [hind] using hInd (b - i) (by omega)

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

private theorem frame_F86 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 8, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9] := by
  have hq0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 8 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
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
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 0 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 0 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 16 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_F176 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [18, 16, 13, 5, 17, 6, 9, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 1) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9] := by
  have hq0 : q 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 5 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 17 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 6 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hq5, hl5]
  have hl7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    rw [hq6, hl6]
  have hl8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7, hl7]
  have hl9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hl8]
  have hl10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hl9]
  have hl11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hl10]
  have hl12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [hq11, hl11]
  have hl13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 1 := hBoundary
  have hb12 : backCarry q L 12 = 1 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 1 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 1 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 1 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 1 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 1 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 0 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 0 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 9 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 16 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 11 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 9 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 13 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 14 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 16 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 9 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

private theorem frame_A6 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hRoom : 14 ≤ L)
    (hPrefix : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9, q 10, q 11, q 12] = [9, 16, 11, 9, 13, 14, 16, 9, 9, 9, 9, 9, 9])
    (hBoundary : backCarry q L 13 = 0) :
    carry q L = 1 ∧
    [carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9, carry q 10, carry q 11, carry q 12, carry q 13] = [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    [backCarry q L 0, backCarry q L 1, backCarry q L 2, backCarry q L 3, backCarry q L 4, backCarry q L 5, backCarry q L 6, backCarry q L 7, backCarry q L 8, backCarry q L 9, backCarry q L 10, backCarry q L 11, backCarry q L 12, backCarry q L 13] = [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] ∧
    [nextColumns q L 0, nextColumns q L 1, nextColumns q L 2, nextColumns q L 3, nextColumns q L 4, nextColumns q L 5, nextColumns q L 6, nextColumns q L 7, nextColumns q L 8, nextColumns q L 9, nextColumns q L 10, nextColumns q L 11, nextColumns q L 12] = [10, 6, 9, 2, 4, 9, 12, 6, 9, 9, 9, 9, 9] := by
  have hq0 : q 0 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hPrefix
    exact he
  have hq1 : q 1 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[1]?.getD 0) hPrefix
    exact he
  have hq2 : q 2 = 11 := by
    have he := congrArg (fun xs : List Nat => xs[2]?.getD 0) hPrefix
    exact he
  have hq3 : q 3 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[3]?.getD 0) hPrefix
    exact he
  have hq4 : q 4 = 13 := by
    have he := congrArg (fun xs : List Nat => xs[4]?.getD 0) hPrefix
    exact he
  have hq5 : q 5 = 14 := by
    have he := congrArg (fun xs : List Nat => xs[5]?.getD 0) hPrefix
    exact he
  have hq6 : q 6 = 16 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hPrefix
    exact he
  have hq7 : q 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hPrefix
    exact he
  have hq8 : q 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hPrefix
    exact he
  have hq9 : q 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hPrefix
    exact he
  have hq10 : q 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hPrefix
    exact he
  have hq11 : q 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hPrefix
    exact he
  have hq12 : q 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hPrefix
    exact he
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hl3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hl2]
  have hl4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hq3, hl3]
  have hl5 : carry q 5 = 1 := by
    change (q 4 + carry q 4) / 10 = 1
    rw [hq4, hl4]
  have hl6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    rw [hq5, hl5]
  have hl7 : carry q 7 = 1 := by
    change (q 6 + carry q 6) / 10 = 1
    rw [hq6, hl6]
  have hl8 : carry q 8 = 1 := by
    change (q 7 + carry q 7) / 10 = 1
    rw [hq7, hl7]
  have hl9 : carry q 9 = 1 := by
    change (q 8 + carry q 8) / 10 = 1
    rw [hq8, hl8]
  have hl10 : carry q 10 = 1 := by
    change (q 9 + carry q 9) / 10 = 1
    rw [hq9, hl9]
  have hl11 : carry q 11 = 1 := by
    change (q 10 + carry q 10) / 10 = 1
    rw [hq10, hl10]
  have hl12 : carry q 12 = 1 := by
    change (q 11 + carry q 11) / 10 = 1
    rw [hq11, hl11]
  have hl13 : carry q 13 = 1 := by
    change (q 12 + carry q 12) / 10 = 1
    rw [hq12, hl12]
  have hb13 : backCarry q L 13 = 0 := hBoundary
  have hb12 : backCarry q L 12 = 0 := by
    simpa only [hq12, hb13] using back_step q L 12 ha (by omega)
  have hb11 : backCarry q L 11 = 0 := by
    simpa only [hq11, hb12] using back_step q L 11 ha (by omega)
  have hb10 : backCarry q L 10 = 0 := by
    simpa only [hq10, hb11] using back_step q L 10 ha (by omega)
  have hb9 : backCarry q L 9 = 0 := by
    simpa only [hq9, hb10] using back_step q L 9 ha (by omega)
  have hb8 : backCarry q L 8 = 0 := by
    simpa only [hq8, hb9] using back_step q L 8 ha (by omega)
  have hb7 : backCarry q L 7 = 0 := by
    simpa only [hq7, hb8] using back_step q L 7 ha (by omega)
  have hb6 : backCarry q L 6 = 1 := by
    simpa only [hq6, hb7] using back_step q L 6 ha (by omega)
  have hb5 : backCarry q L 5 = 1 := by
    simpa only [hq5, hb6] using back_step q L 5 ha (by omega)
  have hb4 : backCarry q L 4 = 1 := by
    simpa only [hq4, hb5] using back_step q L 4 ha (by omega)
  have hb3 : backCarry q L 3 = 1 := by
    simpa only [hq3, hb4] using back_step q L 3 ha (by omega)
  have hb2 : backCarry q L 2 = 1 := by
    simpa only [hq2, hb3] using back_step q L 2 ha (by omega)
  have hb1 : backCarry q L 1 = 1 := by
    simpa only [hq1, hb2] using back_step q L 1 ha (by omega)
  have hb0 : backCarry q L 0 = 1 := by
    simpa only [hq0, hb1] using back_step q L 0 ha (by omega)
  have hGrow : carry q L = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hb0
  have hn0 : nextColumns q L 0 = 10 := by
    have he := next_column_overflow_outer q L (by omega) hGrow
    omega
  have hn1 : nextColumns q L 1 = 6 := by
    have he := growing_balance q L 1 ha (by omega) (by omega) hGrow
    omega
  have hn2 : nextColumns q L 2 = 9 := by
    have he := growing_balance q L 2 ha (by omega) (by omega) hGrow
    omega
  have hn3 : nextColumns q L 3 = 2 := by
    have he := growing_balance q L 3 ha (by omega) (by omega) hGrow
    omega
  have hn4 : nextColumns q L 4 = 4 := by
    have he := growing_balance q L 4 ha (by omega) (by omega) hGrow
    omega
  have hn5 : nextColumns q L 5 = 9 := by
    have he := growing_balance q L 5 ha (by omega) (by omega) hGrow
    omega
  have hn6 : nextColumns q L 6 = 12 := by
    have he := growing_balance q L 6 ha (by omega) (by omega) hGrow
    omega
  have hn7 : nextColumns q L 7 = 6 := by
    have he := growing_balance q L 7 ha (by omega) (by omega) hGrow
    omega
  have hn8 : nextColumns q L 8 = 9 := by
    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow
    omega
  have hn9 : nextColumns q L 9 = 9 := by
    have he := growing_balance q L 9 ha (by omega) (by omega) hGrow
    omega
  have hn10 : nextColumns q L 10 = 9 := by
    have he := growing_balance q L 10 ha (by omega) (by omega) hGrow
    omega
  have hn11 : nextColumns q L 11 = 9 := by
    have he := growing_balance q L 11 ha (by omega) (by omega) hGrow
    omega
  have hn12 : nextColumns q L 12 = 9 := by
    have he := growing_balance q L 12 ha (by omega) (by omega) hGrow
    omega
  refine ⟨hGrow, ?_, ?_, ?_⟩
  · simp only [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13]
  · simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13]
  · simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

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

theorem f_back_one_a_back_zero_future
    (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 13 ≤ L)
    (hp : [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7,
      f 8, f 9, f 10, f 11, f 12] =
      [18, 16, 13, 5, f 4, 6, 9, 9, 9, 9, 9, 9, 9])
    (h4 : f 4 = 8 ∨ f 4 = 17)
    (hFBack6 : backCarry f L 6 = 1)
    (hABack7 : backCarry (nextColumns f L) (L + 1) 7 = 0) :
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
  have hf0 : f 0 = 18 := by
    have he := congrArg (fun xs : List Nat => xs[0]?.getD 0) hp
    exact he
  have hf6 : f 6 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hp
    exact he
  have hf7 : f 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hp
    exact he
  have hf8 : f 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hp
    exact he
  have hf9 : f 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hp
    exact he
  have hf10 : f 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hp
    exact he
  have hf11 : f 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hp
    exact he
  have hf12 : f 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hp
    exact he
  have hL14 : 14 ≤ L := by
    by_cases hEq : L = 13
    · have hi : L - 1 - 0 = 12 := by omega
      have hs : f 0 = f 12 := by
        simpa only [hi] using hf.2.2.2.1 0 (by omega)
      exact False.elim ((by decide : (18 : Nat) ≠ 9)
        (hf0.symm.trans (hs.trans hf12)))
    · omega
  have hFNine : ∀ i, 6 ≤ i → i < 13 → f i = 9 := by
    intro i hi hj
    have hCases : i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf6
    · exact hf7
    · exact hf8
    · exact hf9
    · exact hf10
    · exact hf11
    · exact hf12
  have hFBack13 : backCarry f L 13 = 1 := by
    have he := back_nines f L 6 13 hf (by omega) (by omega)
      hFNine 6 (by omega) (by omega)
    exact he.symm.trans hFBack6
  have hInitial : carry f L = 1 ∧
      [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,a 9,a 10,a 11,a 12] =
        [9,16,11,9,13,14,16,9,9,9,9,9,9] := by
    rcases h4 with h4 | h4
    · have hpx : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] =
          [18,16,13,5,8,6,9,9,9,9,9,9,9] := by
        simpa only [h4] using hp
      obtain ⟨hg,_hl,_hb,hn⟩ := frame_F86 f L hf hL14 hpx hFBack13
      exact ⟨hg,hn⟩
    · have hpx : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11,f 12] =
          [18,16,13,5,17,6,9,9,9,9,9,9,9] := by
        simpa only [h4] using hp
      obtain ⟨hg,_hl,_hb,hn⟩ := frame_F176 f L hf hL14 hpx hFBack13
      exact ⟨hg,hn⟩
  obtain ⟨hFGrow,hAPrefix⟩ := hInitial
  have hAdmA : Admissible (L + 1) a := by
    have he := NormalizationBridge.admissible_next f L hf
    simpa only [nextWidth,hFGrow,Nat.one_ne_zero,if_true,if_false,Nat.add_assoc] using he
  have ha7 : a 7 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[7]?.getD 0) hAPrefix
    exact he
  have ha8 : a 8 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[8]?.getD 0) hAPrefix
    exact he
  have ha9 : a 9 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[9]?.getD 0) hAPrefix
    exact he
  have ha10 : a 10 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[10]?.getD 0) hAPrefix
    exact he
  have ha11 : a 11 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[11]?.getD 0) hAPrefix
    exact he
  have ha12 : a 12 = 9 := by
    have he := congrArg (fun xs : List Nat => xs[12]?.getD 0) hAPrefix
    exact he
  have hANine : ∀ i, 7 ≤ i → i < 13 → a i = 9 := by
    intro i hi hj
    have hCases : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha7
    · exact ha8
    · exact ha9
    · exact ha10
    · exact ha11
    · exact ha12
  have hABack13 : backCarry a (L + 1) 13 = 0 := by
    have he := back_nines a (L + 1) 7 13 hAdmA (by omega) (by omega)
      hANine 7 (by omega) (by omega)
    exact he.symm.trans hABack7
  obtain ⟨hAGrow,_hALow,_hABack,hEPrefix⟩ :=
    frame_A6 a (L + 1) hAdmA (by omega) hAPrefix hABack13
  change [e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,e 12] =
    [10,6,9,2,4,9,12,6,9,9,9,9,9] at hEPrefix
  have hAdmE : Admissible (L + 2) e := by
    have he := NormalizationBridge.admissible_next a (L + 1) hAdmA
    simpa only [nextWidth,hAGrow,Nat.one_ne_zero,if_true,if_false,Nat.add_assoc] using he
  have hEPrefix9 : [e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8] =
      [10,6,9,2,4,9,12,6,9] := by
    have he := congrArg (fun xs : List Nat => xs.take 9) hEPrefix
    exact he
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

#print axioms f_back_one_a_back_zero_future
end P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture
