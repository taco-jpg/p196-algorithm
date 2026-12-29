import SeventeenOneNineNineFuture26

namespace P196.Research.FutureNineFrame
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineFuture25
open P196.Research.SeventeenOneNineNineFuture26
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

def Frame (q : Nat → Nat) (L i : Nat) : Prop :=
  q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧
  nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) i = 0

theorem frame_next_support_and_nine_preservation
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    (q (i + 1) = 9 ∨ q (i + 1) = 14 ∨ q (i + 1) = 15 ∨ q (i + 1) = 16) ∧
    (q (i + 1) = 9 → Frame q L (i + 1)) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  change q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧
    B i = 9 ∧ carry B i = 1 ∧ carry C i = 0 at hFrame
  obtain ⟨qi, qli, qhi, bi, bli, cli⟩ := hFrame
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have qhNextBit := row_bit q L (L - (i + 1)) hq (Nat.sub_le L (i + 1))
  have qhNext : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L i hq (by omega)
    rw [qhi, qi] at he
    omega
  have qlNext : carry q (i + 1) = 0 := by rw [row_low q i, qi, qli]
  have bNext : B (i + 1) = q (i + 1) % 10 := by
    have he := row_grow q L i hq hi hg
    simpa only [qlNext, Nat.add_zero, qi, qhNext] using he
  have blNext : carry B (i + 1) = 1 := by rw [row_low B i, bi, bli]
  have ci : C i = (9 + carry B ((L + 1) - (i + 1))) % 10 := by
    have he : C i = (B i + carry B i) % 10 +
        (B i + carry B ((L + 1) - (i + 1))) % 10 :=
      row_ng B (L + 1) i hB (by omega) hB0
    rw [bi, bli] at he
    change C i = 0 + (9 + carry B ((L + 1) - (i + 1))) % 10 at he
    simpa only [Nat.zero_add] using he
  have clNext : carry C (i + 1) = 0 := by
    rw [row_low C i, cli, Nat.add_zero, ci]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  have cNext : C (i + 1) = (B (i + 1) + 1) % 10 +
      (B (i + 1) + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [blNext] using row_ng B (L + 1) (i + 1) hB (by omega) hB0
  have bhNext : carry B ((L + 1) - (i + 1)) =
      (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 :=
    row_high B (L + 1) (i + 1) hB (by omega)
  have chNext : carry C ((L + 1) - (i + 1)) =
      (C (i + 1) + carry C ((L + 1) - (i + 2))) / 10 :=
    row_high C (L + 1) (i + 1) hC (by omega)
  have zPrev : C i =
      (9 + (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10) % 10 := by
    rw [bhNext] at ci
    exact ci
  have smallPrev : C i % 10 +
      (C i + (C (i + 1) + carry C ((L + 1) - (i + 2))) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) i hC (by omega) hC0
    simp only [cli, Nat.add_zero, chNext] at he
    rw [← he]
    exact hsmall i (by omega)
  have smallNext : C (i + 1) % 10 +
      (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC (by omega) hC0
    simp only [clNext, Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 1) (by omega)
  have qNextLower : 9 ≤ q (i + 1) := by
    have bit := row_bit q L (L - (i + 2)) hq (Nat.sub_le L (i + 2))
    have he : carry q (L - (i + 1)) =
        (q (i + 1) + carry q (L - (i + 2))) / 10 :=
      row_high q L (i + 1) hq hi
    rw [qhNext] at he
    omega
  have support := nine_nine_next_filter (q (i + 1))
    (carry B ((L + 1) - (i + 2))) (carry C ((L + 1) - (i + 2)))
    (B (i + 1)) (C (i + 1)) (C i) qNextLower (hq.2.2.1 (i + 1) hi)
    (row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le (L + 1) (i + 2)))
    (row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le (L + 1) (i + 2)))
    bNext cNext zPrev smallPrev smallNext
  refine ⟨support, ?_⟩
  intro hnine
  change q (i + 1) = 9 ∧ carry q (i + 1) = 0 ∧
    carry q (L - (i + 1)) = 1 ∧ B (i + 1) = 9 ∧
    carry B (i + 1) = 1 ∧ carry C (i + 1) = 0
  refine ⟨hnine, qlNext, qhNext, ?_, blNext, clNext⟩
  simpa only [hnine] using bNext

theorem frame25_from_selected_history
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    Frame q L 25 := by
  obtain ⟨qh25, _⟩ := one_nine_nine_future25_forced_carries q L hq hB hL
    hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have ql24 : carry q 24 = 0 := by
    have bit := row_bit q L 23 hq (by omega)
    rw [row_low q 23, h23]
    omega
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have qh24 : carry q (L - 24) = 1 := by
    have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
      row_high q L 24 hq (by omega)
    rw [h24, qh25] at he
    exact he
  have b24 : B 24 = 11 := by
    have he := row_grow q L 23 hq (by omega) hg
    simpa only [ql24, h24, h23, qh24] using he
  have b25 : B 25 = 9 := by
    have he := row_grow q L 24 hq (by omega) hg
    simpa only [ql25, h25, h24, qh25] using he
  have bl24bit := row_bit B (L + 1) 24 hB (by omega)
  have bh25bit := row_bit B (L + 1) ((L + 1) - 25) hB (Nat.sub_le (L + 1) 25)
  have bl25 : carry B 25 = 1 := by
    rw [row_low B 24, b24]
    omega
  have c24 : C 24 ≤ 4 := by
    have he : C 24 = (B 24 + carry B 24) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 :=
      row_ng B (L + 1) 24 hB (by omega) hB0
    rw [b24] at he
    omega
  have cl25 : carry C 25 = 0 := by
    have bit := row_bit C (L + 1) 24 hC (by omega)
    rw [row_low C 24]
    omega
  exact ⟨h25, ql25, qh25, b25, bl25, cl25⟩

#print axioms frame_next_support_and_nine_preservation
#print axioms frame25_from_selected_history
end P196.Research.FutureNineFrame
