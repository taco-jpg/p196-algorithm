import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Direct196Nongrowth.GrowingMatchedOffset

/-! Four-generation obstruction for the actual pair prefix [10,16,2].
This new draft remains uncompiled until its exact native receipts are published.
All predecessor rows, widths and reflected carries are the actual ones. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open DecimalZeroGap DecimalPrefixObstruction
open P196.Direct196Nongrowth.GrowingMatchedOffset
namespace P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo

private theorem no_output_one_seven_zero
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 1 7 0) : False := by
  have hN := input_width_ge_four q N 1 7 0 ha hp (by decide) (by decide)
  have h0 := hp.2.1
  have h1 := hp.2.2.1
  have h2 := hp.2.2.2
  have hbN := carry_bounded q N ha.2.2.1 N (Nat.le_refl _)
  have hc : carry q N = 1 := by
    by_cases hz : carry q N = 0
    · have he := no_overflow_outer_ge_two q N ha hz
      omega
    · omega
  have ho := next_column_overflow_outer q N ha.1 hc
  have hlb := carry_bounded q N ha.2.2.1 1 (by omega)
  have hpos := ha.2.1
  have hq0 : q 0 = 10 := by omega
  have hl1 : carry q 1 = 1 := by omega
  have hoff := physical_matched_growing_offset q N 1 1 6 1 ha
    ⟨by decide, by omega⟩ hc
    (by change q 0 = 10; exact hq0) hl1
    (by change carry q N = 1; exact hc) h1 (by decide)
  have hq1 : q 1 = 6 + 9 * carry q (N - 1) := hoff.1
  have he2 := next_column_overflow_interior q N 2 (by decide) (by omega)
    ha.2.2.2.1 hc
  have hcol := column_equation q 2
  simp only [Nat.reduceAdd, Nat.reduceSub] at he2 hcol
  have hidx : N - 2 + 1 = N - 1 := by omega
  rw [hidx] at he2
  have hb1 := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le _ _)
  omega

private theorem inverse_two_fourteen_zero
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 2 14 0) :
    carry q N = 0 ∧ Prefix q N 1 7 0 := by
  have hN := input_width_ge_four q N 2 14 0 ha hp (by decide) (by decide)
  have hbN := carry_bounded q N ha.2.2.1 N (Nat.le_refl _)
  have hc : carry q N = 0 := by
    by_cases hz : carry q N = 0
    · exact hz
    · have hc1 : carry q N = 1 := by omega
      have he := overflow_outer_two_second_le_eleven q N ha (by omega) hc1 hp.2.1
      have h1 := hp.2.2.1
      omega
  have h0 := even_no_overflow_inverse q N 0 1 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have h1 := even_no_overflow_inverse q N 1 7 ha (by omega) hc h0.2.1
    (by simpa only [Nat.sub_zero] using h0.2.2) hp.2.2.1
  have hidx : N - 1 - 1 = N - 2 := by omega
  have hback2 : carry q (N - 2) = 0 := by
    simpa only [hidx] using h1.2.2
  have h2 := even_no_overflow_inverse q N 2 0 ha (by omega) hc h1.2.1
    hback2 hp.2.2.2
  exact ⟨hc, by omega, h0.1, h1.1, h2.1⟩

private theorem inverse_five_eight_one
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 5 8 1) :
    carry q N = 0 ∧ Prefix q N 2 14 0 := by
  have hN := input_width_ge_four q N 5 8 1 ha hp (by decide) (by decide)
  have h0 := hp.2.1
  have h1 := hp.2.2.1
  have h2 := hp.2.2.2
  have hbN := carry_bounded q N ha.2.2.1 N (Nat.le_refl _)
  have hb1 := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le _ _)
  have hb2 := carry_bounded q N ha.2.2.1 (N - 2) (Nat.sub_le _ _)
  have hb3 := carry_bounded q N ha.2.2.1 (N - 3) (Nat.sub_le _ _)
  have hq0b := ha.2.2.1 0 ha.1
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have hl1rec : carry q 1 = q 0 / 10 := rfl
  have hidx1 : N - 1 - 1 = N - 2 := by omega
  have hidx2 : N - 1 - 2 = N - 3 := by omega
  have hc : carry q N = 0 := by
    by_cases hz : carry q N = 0
    · exact hz
    · have hc1 : carry q N = 1 := by omega
      have ho := next_column_overflow_outer q N ha.1 hc1
      have ht0 := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
      simp only [Nat.sub_zero, hc1] at ht0
      have hq0 : q 0 = 14 := by omega
      have hl1 : carry q 1 = 1 := by omega
      have hoff := physical_matched_growing_offset q N 1 5 3 1 ha
        ⟨by decide, by omega⟩ hc1
        (by change q 0 = 14; exact hq0) hl1
        (by change carry q N = 1; exact hc1) h1 (by decide)
      have hq1 : q 1 = 3 + 9 * carry q (N - 1) := hoff.1
      have he2 := next_column_overflow_interior q N 2 (by decide) (by omega)
        ha.2.2.2.1 hc1
      have hcol := column_equation q 2
      simp only [Nat.reduceAdd, Nat.reduceSub] at he2 hcol
      have hidx : N - 2 + 1 = N - 1 := by omega
      rw [hidx] at he2
      omega
  have ht0 := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
  have he0 := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hc
  have hl0 : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hl0, hc, h0] at ht0 he0
  have hq0 : q 0 = 2 := by omega
  have hl1 : carry q 1 = 0 := by omega
  have hback1 : carry q (N - 1) = 1 := by omega
  have ht1 := (folded_carry_transition q N 1 (by omega) ha.2.2.2.1).2
  rw [hidx1, hback1] at ht1
  have he1 := next_column_no_overflow q N 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd, Nat.reduceSub] at he1
  rw [hidx1, h1, hl1, hback1] at he1
  have hl2rec : carry q 2 = q 1 / 10 := by
    change (q 1 + carry q 1) / 10 = q 1 / 10
    rw [hl1, Nat.add_zero]
  have hq1 : q 1 = 14 := by omega
  have hl2 : carry q 2 = 1 := by omega
  have hback2 : carry q (N - 2) = 0 := by omega
  have ht2 := (folded_carry_transition q N 2 (by omega) ha.2.2.2.1).2
  rw [hidx2, hback2] at ht2
  have he2 := next_column_no_overflow q N 2 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd, Nat.reduceSub] at he2
  rw [hidx2, h2, hl2, hback2] at he2
  have hl3rec : carry q 3 = (q 2 + 1) / 10 := by
    change (q 2 + carry q 2) / 10 = (q 2 + 1) / 10
    rw [hl2]
  have hq2 : q 2 = 0 := by omega
  exact ⟨hc, by omega, hq0, hq1, hq2⟩

private theorem inverse_ten_sixteen_two
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 10 16 2) :
    carry q N = 0 ∧ Prefix q N 5 8 1 := by
  have hN := input_width_ge_four q N 10 16 2 ha hp (by decide) (by decide)
  have h0 := hp.2.1
  have h1 := hp.2.2.1
  have hbN := carry_bounded q N ha.2.2.1 N (Nat.le_refl _)
  have hb1 := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le _ _)
  have hq0b := ha.2.2.1 0 ha.1
  have hc : carry q N = 0 := by
    by_cases hz : carry q N = 0
    · exact hz
    · have hc1 : carry q N = 1 := by omega
      have ho := next_column_overflow_outer q N ha.1 hc1
      have hl1 : carry q 1 = 0 := by omega
      have hq0 : q 0 = 9 := by omega
      have ht0 := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
      simp only [Nat.sub_zero, hc1, hq0] at ht0
      have hback1 : carry q (N - 1) = 1 := by omega
      have hd0 := folded_delay_update q N 0 ha.1 ha.2.2.2.1
      simp only [Nat.zero_add, Nat.sub_zero, hq0, hback1] at hd0
      have hdelay : extended q N (N - 1) = 0 := by omega
      have he1 := folded_emission_overflow q N 1 (by omega) hc1
      have hm : (q 1 + carry q 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      omega
  have h0 := even_no_overflow_inverse q N 0 5 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have h1 := even_no_overflow_inverse q N 1 8 ha (by omega) hc h0.2.1
    (by simpa only [Nat.sub_zero] using h0.2.2) hp.2.2.1
  have hidx : N - 1 - 1 = N - 2 := by omega
  have hback2 : carry q (N - 2) = 0 := by
    simpa only [hidx] using h1.2.2
  have h2 := even_no_overflow_inverse q N 2 1 ha (by omega) hc h1.2.1
    hback2 hp.2.2.2
  exact ⟨hc, by omega, h0.1, h1.1, h2.1⟩

private theorem no_two_step_two_fourteen_zero
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q) :
    ¬ Prefix (iterPairs q N 2).2 (iterPairs q N 2).1 2 14 0 := by
  intro hp
  have hu := admissible_next q N ha
  obtain ⟨_, hprev⟩ := inverse_two_fourteen_zero (nextColumns q N)
    (nextWidth q N) hu hp
  exact no_output_one_seven_zero q N ha hprev

private theorem no_three_step_five_eight_one
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q) :
    ¬ Prefix (iterPairs q N 3).2 (iterPairs q N 3).1 5 8 1 := by
  intro hp
  let u := nextColumns q N
  let W := nextWidth q N
  let v := nextColumns u W
  let L := nextWidth u W
  have hu : Admissible W u := admissible_next q N ha
  have hv : Admissible L v := admissible_next u W hu
  have hNext : Prefix (nextColumns v L) (nextWidth v L) 5 8 1 := hp
  obtain ⟨_, hprev⟩ := inverse_five_eight_one v L hv hNext
  exact no_two_step_two_fourteen_zero q N ha hprev

theorem no_four_step_prefix_ten_sixteen_two
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q) :
    ¬ Prefix (iterPairs q N 4).2 (iterPairs q N 4).1 10 16 2 := by
  intro hp
  let u := nextColumns q N
  let W := nextWidth q N
  let v := nextColumns u W
  let L := nextWidth u W
  let w := nextColumns v L
  let M := nextWidth v L
  have hu : Admissible W u := admissible_next q N ha
  have hv : Admissible L v := admissible_next u W hu
  have hw : Admissible M w := admissible_next v L hv
  have hNext : Prefix (nextColumns w M) (nextWidth w M) 10 16 2 := hp
  obtain ⟨_, hprev⟩ := inverse_ten_sixteen_two w M hw hNext
  exact no_three_step_five_eight_one q N ha hprev

theorem actual196_after_four_no_prefix_ten_sixteen_two
    (t W : Nat) (d : Nat → Nat) (ht : 4 ≤ t)
    (hd : Canonical (orbit 196 t) d W) :
    ¬ Prefix (columnSum d W) W 10 16 2 := by
  have hpos := orbit_positive 196 (by decide) (t - 4)
  obtain ⟨e, N, he⟩ := canonical_exists (orbit 196 (t - 4)) hpos
  let q := columnSum e N
  have ha : Admissible N q :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 4)) e N he
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation
    (orbit 196 (t - 4)) e q N 4 he (fun _ _ => rfl)
  have hs : t - 4 + 4 = t := by omega
  have horbit := LychrelCertificates.orbit_add 196 (t - 4) 4
  rw [hs] at horbit
  have hcan : Canonical (orbit (orbit 196 (t - 4)) 4) d W := by
    rw [← horbit]
    exact hd
  have hno := no_four_step_prefix_ten_sixteen_two q N ha
  intro hp
  exact hno ((represented_prefix_iff (orbit (orbit 196 (t - 4)) 4)
    f d (iterPairs q N 4).2 (iterPairs q N 4).1 W 10 16 2 hf hcan hrep).mpr hp)

#print axioms no_four_step_prefix_ten_sixteen_two
#print axioms actual196_after_four_no_prefix_ten_sixteen_two
end P196.Direct196Nongrowth.Earlier100PrefixTenSixteenTwo
