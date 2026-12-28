import FutureNineFirstExit

namespace P196.Research.FutureNineGlobalCuts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.FutureNineFrame P196.Research.FutureNineFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem high_one_support_scalar (x b t : Nat)
    (hx : x = 9 ∨ x = 14 ∨ x = 15 ∨ x = 16)
    (ht : t ≤ 1) (hb : b = x % 10) (he : 1 = (b + t) / 10) :
    x = 9 ∧ t = 1 := by
  rcases hx with h | h | h | h <;> omega

private theorem high_b_one_preserves
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i)
    (hHigh : carry (nextColumns q L) ((L + 1) - (i + 1)) = 1) :
    Frame q L (i + 1) ∧
      carry (nextColumns q L) ((L + 1) - (i + 2)) = 1 := by
  have step := frame_next_support_and_nine_preservation q L i
    hq hB hi hg hB0 hC0 hsmall hFrame
  have qi : q i = 9 := hFrame.1
  have qli : carry q i = 0 := hFrame.2.1
  have qhi : carry q (L - i) = 1 := hFrame.2.2.1
  have qhBit := row_bit q L (L - (i + 1)) hq (Nat.sub_le L (i + 1))
  have qh : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L i hq (by omega)
    rw [qhi, qi] at he
    omega
  have ql : carry q (i + 1) = 0 := by rw [row_low q i, qi, qli]
  have bNext : nextColumns q L (i + 1) = q (i + 1) % 10 := by
    have he := row_grow q L i hq hi hg
    simpa only [ql, Nat.add_zero, qi, qh] using he
  have bHigh := row_high (nextColumns q L) (L + 1) (i + 1) hB (by omega)
  change carry (nextColumns q L) ((L + 1) - (i + 1)) =
    (nextColumns q L (i + 1) + carry (nextColumns q L) ((L + 1) - (i + 2))) / 10 at bHigh
  rw [hHigh] at bHigh
  have bBit := row_bit (nextColumns q L) (L + 1) ((L + 1) - (i + 2))
    hB (Nat.sub_le (L + 1) (i + 2))
  have h := high_one_support_scalar (q (i + 1)) (nextColumns q L (i + 1))
    (carry (nextColumns q L) ((L + 1) - (i + 2))) step.1 bBit bNext bHigh
  exact ⟨step.2 h.1, h.2⟩

theorem same_frame_reflected_b_zero
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 0 := by
  have hBit := row_bit (nextColumns q L) (L + 1) ((L + 1) - (i + 1))
    hB (Nat.sub_le (L + 1) (i + 1))
  by_cases hZero : carry (nextColumns q L) ((L + 1) - (i + 1)) = 0
  · exact hZero
  · have hOne : carry (nextColumns q L) ((L + 1) - (i + 1)) = 1 := by omega
    obtain ⟨j, hij, hjL, _, hValues⟩ :=
      actual_frame_has_first_exit q L i hq hB hi hg hB0 hC0 hsmall hFrame
    have alln : ∀ n, i + n < L → Frame q L (i + n) ∧
        carry (nextColumns q L) ((L + 1) - ((i + n) + 1)) = 1 := by
      intro n
      induction n with
      | zero =>
        intro _
        simpa only [Nat.add_zero] using And.intro hFrame hOne
      | succ n ih =>
        intro hn
        have hCurrent := ih (by omega)
        have hs := high_b_one_preserves q L (i + n) hq hB (by omega)
          hg hB0 hC0 hsmall hCurrent.1 hCurrent.2
        simpa only [Nat.add_assoc] using hs
    have hIndex : i + (j - i) = j := by omega
    have hLast := alln (j - i) (by omega)
    rw [hIndex] at hLast
    have hjNine : q j = 9 := hLast.1.1
    rcases hValues with h | h | h <;> omega

theorem same_frame_future_cuts
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    Frame q L i ∧
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 0 ∧
    nextColumns (nextColumns q L) (L + 1) i = 9 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 1)) = 1 := by
  have hb := same_frame_reflected_b_zero q L i hq hB hi hg hB0 hC0 hsmall hFrame
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change carry B ((L + 1) - (i + 1)) = 0 at hb
  have bi : B i = 9 := hFrame.2.2.2.1
  have bli : carry B i = 1 := hFrame.2.2.2.2.1
  have cli : carry C i = 0 := hFrame.2.2.2.2.2
  have ci : C i = 9 := by
    have he := row_ng B (L + 1) i hB (by omega) hB0
    simpa only [bi, bli, hb] using he
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have cBit := row_bit C (L + 1) ((L + 1) - (i + 1))
    hC (Nat.sub_le (L + 1) (i + 1))
  have ch : carry C ((L + 1) - (i + 1)) = 1 := by
    have he := row_ng C (L + 1) i hC (by omega) hC0
    have hs : nextColumns C (L + 1) i ≤ 9 := hsmall i (by omega)
    rw [ci, cli] at he
    omega
  exact ⟨hFrame, hb, ci, ch⟩

#print axioms same_frame_reflected_b_zero
#print axioms same_frame_future_cuts
end P196.Research.FutureNineGlobalCuts
