import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary

open DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A simultaneous cross-row upper-one port propagates toward carry q 0.
This symbolic finite induction uses the actual growing width L+1.
No fixed-word search, state census, native call, or accepted-proof replay.
-/

private theorem remaining_step
    (L k n : Nat) (h : L - (k + 1) = n + 1) :
    k + 1 < L ∧ L - ((k + 1) + 1) = n := by
  omega

private theorem sub_one_then_index (L k : Nat) :
    L - 1 - k = L - (k + 1) := by
  omega

private theorem growing_cut_inner_index (L k : Nat) :
    (L + 1) - 1 - k = L - k := by
  omega

private theorem growing_next_cut_index (L k : Nat) :
    (L + 1) - ((k + 1) + 1) = L - (k + 1) := by
  omega

private theorem bounded_residue_nine
    (x : Nat) (hx : x ≤ 18) (hm : x % 10 = 9) : x = 9 := by
  have hd := Nat.mod_add_div x 10
  omega

private theorem small_high_one
    (x b : Nat) (hx : x ≤ 9) (hb : b ≤ 1)
    (h : (x + b) / 10 = 1) : x = 9 ∧ b = 1 := by
  omega

private theorem nine_high_one
    (b : Nat) (hb : b ≤ 1) (h : (9 + b) / 10 = 1) : b = 1 := by
  omega

private theorem bit_one_of_ne_zero
    (b : Nat) (hb : b ≤ 1) (hn : b ≠ 0) : b = 1 := by
  omega

theorem growing_nine_zero_low_upper_one_forces_next_upper_zero
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hc : carry q L = 1) (k : Nat) (hk : k < L)
    (hq : q k = 9) (hl : carry q (k + 1) = 0)
    (hu : carry q (L - (k + 1)) = 1) :
    carry (nextColumns q L) ((L + 1) - (k + 1)) = 0 := by
  let p : Nat → Nat := nextColumns q L
  have hW : nextWidth q L = L + 1 := by
    unfold nextWidth
    rw [if_neg (by rw [hc]; decide)]
  have haP : Admissible (L + 1) p := by
    have h := CarryHistory.iterPairs_admissible q L 1 ha
    change Admissible (nextWidth q L) (nextColumns q L) at h
    rw [hW] at h
    exact h
  have aux : ∀ n k, L - (k + 1) = n → k < L →
      q k = 9 → carry q (k + 1) = 0 →
      carry q (L - (k + 1)) = 1 →
      carry p ((L + 1) - (k + 1)) = 1 → False := by
    intro n
    induction n with
    | zero =>
        intro j hj _hfit _hvalue _hlow hupper _hnext
        rw [hj] at hupper
        cases hupper
    | succ n ih =>
        intro j hj hfit hvalue hlow hupper hnext
        obtain ⟨hfitNext, hremaining⟩ := remaining_step L j n hj
        have hdelay := folded_delay_update q L j hfit ha.2.2.2.1
        rw [sub_one_then_index L j, hvalue, hupper] at hdelay
        have hdelayZero : extended q L (L - (j + 1)) = 0 := hdelay
        have he := folded_emission_overflow q L (j + 1) hfitNext hc
        rw [hlow, hdelayZero] at he
        change p (j + 1) = q (j + 1) % 10 at he
        have hpSmall : p (j + 1) ≤ 9 := by
          rw [he]
          exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
        have hfitP : j + 1 < L + 1 :=
          Nat.lt_trans hfitNext (Nat.lt_succ_self L)
        have hcutP := (folded_carry_transition p (L + 1) (j + 1)
          hfitP haP.2.2.2.1).2
        rw [growing_cut_inner_index L (j + 1), hnext] at hcutP
        have hpBound := carry_bounded p (L + 1) haP.2.2.1
          (L - (j + 1)) (Nat.le_trans (Nat.sub_le L (j + 1)) (Nat.le_succ L))
        obtain ⟨hpNine, hpNext⟩ :=
          small_high_one (p (j + 1)) (carry p (L - (j + 1)))
            hpSmall hpBound hcutP.symm
        have hqNine : q (j + 1) = 9 :=
          bounded_residue_nine (q (j + 1)) (ha.2.2.1 (j + 1) hfitNext)
            (he.symm.trans hpNine)
        have hcutQ := (folded_carry_transition q L (j + 1)
          hfitNext ha.2.2.2.1).2
        rw [sub_one_then_index L (j + 1), hupper, hqNine] at hcutQ
        have hqBound := carry_bounded q L ha.2.2.1
          (L - ((j + 1) + 1)) (Nat.sub_le L ((j + 1) + 1))
        have hupperNext : carry q (L - ((j + 1) + 1)) = 1 :=
          nine_high_one _ hqBound hcutQ.symm
        have hlowNext : carry q ((j + 1) + 1) = 0 := by
          change (q (j + 1) + carry q (j + 1)) / 10 = 0
          rw [hqNine, hlow]
        have hnextNext : carry p ((L + 1) - ((j + 1) + 1)) = 1 := by
          rw [growing_next_cut_index L j]
          exact hpNext
        exact ih (j + 1) hremaining hfitNext hqNine hlowNext hupperNext hnextNext
  have hpBound := carry_bounded p (L + 1) haP.2.2.1
    ((L + 1) - (k + 1)) (Nat.sub_le (L + 1) (k + 1))
  by_cases hpZero : carry p ((L + 1) - (k + 1)) = 0
  · exact hpZero
  · have hpOne : carry p ((L + 1) - (k + 1)) = 1 :=
      bit_one_of_ne_zero _ hpBound hpZero
    exact False.elim (aux (L - (k + 1)) k rfl hk hq hl hu hpOne)

#print axioms P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero

end P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary
