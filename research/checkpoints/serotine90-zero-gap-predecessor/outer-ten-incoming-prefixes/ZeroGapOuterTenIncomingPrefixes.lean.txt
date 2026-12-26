import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

Exact incoming restrictions for a genuine folded target beginning with10.
All coefficients and carries refer to the SAME admissible predecessor.
The all-clock four-column exclusion uses the actual target width.
The separate growing eight-prefix refinement states its input-width guard.
No numeral split, orbit occurrence, or unprovided predecessor is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem growing_outer_ten
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hi1 : 1 < V) (hg : carry v V = 1)
    (h0 : nextColumns v V 0 = 10) :
    v 0 = 9 ∧ carry v 1 = 0 ∧ carry v (V - 1) = 1 ∧
      nextColumns v V 1 = v 1 % 10 := by
  have hb0 := hv.2.2.1 0 hv.1
  have hh1 := carry_bounded v V hv.2.2.1 (V - 1) (Nat.sub_le _ _)
  have he0 := next_column_overflow_outer v V hv.1 hg
  rw [h0] at he0
  have hv0 : v 0 = 9 := by omega
  have hl1 : carry v 1 = 0 := by omega
  have ht0 : (v 0 + carry v (V - 1)) / 10 = 1 := by
    have h := (folded_carry_transition v V 0 hv.1 hv.2.2.2.1).2
    simpa only [Nat.sub_zero, hg] using h.symm
  have hh1eq : carry v (V - 1) = 1 := by
    rw [hv0] at ht0
    omega
  have hd0 :
      extended v V (V - 1) = (9 + carry v (V - 1)) % 10 := by
    have h := folded_delay_update v V 0 hv.1 hv.2.2.2.1
    simpa only [Nat.zero_add, Nat.sub_zero, hv0] using h
  have he1 : nextColumns v V 1 = v 1 % 10 := by
    have h := folded_emission_overflow v V 1 hi1 hg
    rw [hl1, hd0, hh1eq] at h
    omega
  exact ⟨hv0, hl1, hh1eq, he1⟩

theorem growing_ten_five_zero_impossible
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 3 ≤ V)
    (hg : carry v V = 1)
    (h0 : nextColumns v V 0 = 10)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 0) :
    False := by
  have hi1 : 1 < V := by omega
  have hi2 : 2 < V := by omega
  have ix1 : V - 1 - 1 = V - 2 := by omega
  have cb := carry_bounded v V hv.2.2.1
  have hh1 := cb (V - 1) (Nat.sub_le _ _)
  have hh2 := cb (V - 2) (Nat.sub_le _ _)
  have hb0 := hv.2.2.1 0 hv.1
  have hb1 := hv.2.2.1 1 hi1
  have he0 := next_column_overflow_outer v V hv.1 hg
  rw [h0] at he0
  have hv0 : v 0 = 9 := by omega
  have hl1 : carry v 1 = 0 := by omega
  have ht0 : (v 0 + carry v (V - 1)) / 10 = 1 := by
    have h := (folded_carry_transition v V 0 hv.1 hv.2.2.2.1).2
    simpa only [Nat.sub_zero, hg] using h.symm
  have hh1eq : carry v (V - 1) = 1 := by
    rw [hv0] at ht0
    omega
  have hd0 :
      extended v V (V - 1) = (9 + carry v (V - 1)) % 10 := by
    have h := folded_delay_update v V 0 hv.1 hv.2.2.2.1
    simpa only [Nat.zero_add, Nat.sub_zero, hv0] using h
  have he1 : v 1 % 10 + (9 + carry v (V - 1)) % 10 = 5 := by
    have h := (folded_emission_overflow v V 1 hi1 hg).symm.trans h1
    simpa only [hl1, Nat.add_zero, hd0] using h
  have ht1 : (v 1 + carry v (V - 2)) / 10 = carry v (V - 1) := by
    have h := (folded_carry_transition v V 1 hi1 hv.2.2.2.1).2
    simpa only [ix1] using h.symm
  have hv1 : v 1 = 15 := by omega
  have hd1 :
      extended v V (V - 2) =
        (v 1 + carry v (V - 2)) % 10 := by
    have h := folded_delay_update v V 1 hi1 hv.2.2.2.1
    simpa only [ix1] using h
  have he2 :
      (v 2 + carry v 2) % 10 +
        (v 1 + carry v (V - 2)) % 10 = 0 := by
    have h := (folded_emission_overflow v V 2 hi2 hg).symm.trans h2
    simpa only [hd1] using h
  rw [hv1] at he2
  omega

theorem all_clock_ten_fourteen_nine_eighteen_impossible
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hW : 4 ≤ nextWidth v V)
    (h0 : nextColumns v V 0 = 10)
    (h1 : nextColumns v V 1 = 14)
    (h2 : nextColumns v V 2 = 9)
    (h3 : nextColumns v V 3 = 18) :
    False := by
  have cb := carry_bounded v V hv.2.2.1
  have hgBound := cb V (Nat.le_refl V)
  have hc : carry v V = 0 ∨ carry v V = 1 := by omega
  rcases hc with hNG | hG
  · have hV : 4 ≤ V := by
      simpa [nextWidth, hNG] using hW
    have hl0 : carry v 0 = 0 := rfl
    have hh1 := cb (V - 1) (Nat.sub_le _ _)
    have hb0 := hv.2.2.1 0 hv.1
    have ht0 : (v 0 + carry v (V - 1)) / 10 = 0 := by
      have h := (folded_carry_transition v V 0 hv.1 hv.2.2.2.1).2
      simpa only [Nat.sub_zero, hNG] using h.symm
    have he0 : v 0 % 10 + (v 0 + carry v (V - 1)) % 10 = 10 := by
      have h := (folded_emission_no_overflow v V 0 hv.1 hv.2.2.2.1 hNG).symm.trans h0
      simpa only [Nat.sub_zero, hl0, Nat.add_zero] using h
    have hv0 : v 0 = 5 := by omega
    have hh1eq : carry v (V - 1) = 0 := by omega
    have hl1 : carry v 1 = 0 := by
      change (v 0 + carry v 0) / 10 = 0
      rw [hv0, hl0]
    have hi1 : 1 < V := by omega
    have ix1 : V - 1 - 1 = V - 2 := by omega
    have hh2 := cb (V - 2) (Nat.sub_le _ _)
    have hb1 := hv.2.2.1 1 hi1
    have ht1 : (v 1 + carry v (V - 2)) / 10 = 0 := by
      have h := (folded_carry_transition v V 1 hi1 hv.2.2.2.1).2
      simpa only [ix1, hh1eq] using h.symm
    have he1 : v 1 % 10 + (v 1 + carry v (V - 2)) % 10 = 14 := by
      have h := (folded_emission_no_overflow v V 1 hi1 hv.2.2.2.1 hNG).symm.trans h1
      simpa only [ix1, hl1, Nat.add_zero] using h
    have hv1 : v 1 = 7 := by omega
    have hh2eq : carry v (V - 2) = 0 := by omega
    have hl2 : carry v 2 = 0 := by
      change (v 1 + carry v 1) / 10 = 0
      rw [hv1, hl1]
    have hi2 : 2 < V := by omega
    have ix2 : V - 1 - 2 = V - 3 := by omega
    have hh3 := cb (V - 3) (Nat.sub_le _ _)
    have hb2 := hv.2.2.1 2 hi2
    have ht2 : (v 2 + carry v (V - 3)) / 10 = 0 := by
      have h := (folded_carry_transition v V 2 hi2 hv.2.2.2.1).2
      simpa only [ix2, hh2eq] using h.symm
    have he2 : v 2 % 10 + (v 2 + carry v (V - 3)) % 10 = 9 := by
      have h := (folded_emission_no_overflow v V 2 hi2 hv.2.2.2.1 hNG).symm.trans h2
      simpa only [ix2, hl2, Nat.add_zero] using h
    have hv2 : v 2 = 4 := by omega
    have hh3eq : carry v (V - 3) = 1 := by omega
    have hl3 : carry v 3 = 0 := by
      change (v 2 + carry v 2) / 10 = 0
      rw [hv2, hl2]
    have hi3 : 3 < V := by omega
    have ix3 : V - 1 - 3 = V - 4 := by omega
    have hh4 := cb (V - 4) (Nat.sub_le _ _)
    have hb3 := hv.2.2.1 3 hi3
    have ht3 : (v 3 + carry v (V - 4)) / 10 = 1 := by
      have h := (folded_carry_transition v V 3 hi3 hv.2.2.2.1).2
      simpa only [ix3, hh3eq] using h.symm
    have he3 : v 3 % 10 + (v 3 + carry v (V - 4)) % 10 = 18 := by
      have h := (folded_emission_no_overflow v V 3 hi3 hv.2.2.2.1 hNG).symm.trans h3
      simpa only [ix3, hl3, Nat.add_zero] using h
    omega
  · have hWV : 4 ≤ V + 1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    have hi1 : 1 < V := by omega
    obtain ⟨_, _, _, he1⟩ := growing_outer_ten v V hv hi1 hG h0
    rw [h1] at he1
    omega

theorem growing_outer_ten_eight_prefix_restriction
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 4 ≤ V)
    (hg : carry v V = 1)
    (h0 : nextColumns v V 0 = 10)
    (h1 : nextColumns v V 1 = 5 ∨ nextColumns v V 1 = 14)
    (h2 : nextColumns v V 2 = 0 ∨ nextColumns v V 2 = 9)
    (h3 : nextColumns v V 3 = 9 ∨ nextColumns v V 3 = 18) :
    nextColumns v V 1 = 5 ∧ nextColumns v V 2 = 9 ∧
    nextColumns v V 3 = 9 ∧ v 0 = 9 ∧ v 1 = 15 ∧
    carry v 1 = 0 ∧ carry v 2 = 1 ∧ carry v (V - 1) = 1 ∧
    ((v 2 = 3 ∧ carry v 3 = 0 ∧ carry v (V - 2) = 0) ∨
     (v 2 = 12 ∧ carry v 3 = 1 ∧ carry v (V - 2) = 1)) := by
  have hi1 : 1 < V := by omega
  have hi2 : 2 < V := by omega
  have hi3 : 3 < V := by omega
  have ix1 : V - 1 - 1 = V - 2 := by omega
  have ix2 : V - 1 - 2 = V - 3 := by omega
  have cb := carry_bounded v V hv.2.2.1
  have hh2 := cb (V - 2) (Nat.sub_le _ _)
  have hh3 := cb (V - 3) (Nat.sub_le _ _)
  have hb1 := hv.2.2.1 1 hi1
  have hb2 := hv.2.2.1 2 hi2
  obtain ⟨hv0, hl1, hh1eq, he1⟩ := growing_outer_ten v V hv hi1 hg h0
  have hu1 : nextColumns v V 1 = 5 := by
    rcases h1 with hfive | hfourteen
    · exact hfive
    · omega
  have ht1 : (v 1 + carry v (V - 2)) / 10 = 1 := by
    have h := (folded_carry_transition v V 1 hi1 hv.2.2.2.1).2
    simpa only [ix1, hh1eq] using h.symm
  have hv1 : v 1 = 15 := by omega
  have hl2 : carry v 2 = 1 := by
    change (v 1 + carry v 1) / 10 = 1
    rw [hv1, hl1]
  have hu2 : nextColumns v V 2 = 9 := by
    rcases h2 with hzero | hnine
    · exact False.elim
        (growing_ten_five_zero_impossible v V hv (by omega) hg h0 hu1 hzero)
    · exact hnine
  have hd1 :
      extended v V (V - 2) =
        (v 1 + carry v (V - 2)) % 10 := by
    have h := folded_delay_update v V 1 hi1 hv.2.2.2.1
    simpa only [ix1] using h
  have he2 : (v 2 + 1) % 10 + (15 + carry v (V - 2)) % 10 = 9 := by
    have h := (folded_emission_overflow v V 2 hi2 hg).symm.trans hu2
    simpa only [hl2, hd1, hv1] using h
  have ht2 : (v 2 + carry v (V - 3)) / 10 = carry v (V - 2) := by
    have h := (folded_carry_transition v V 2 hi2 hv.2.2.2.1).2
    simpa only [ix2] using h.symm
  have hl3 : carry v 3 = (v 2 + 1) / 10 := by
    change (v 2 + carry v 2) / 10 = (v 2 + 1) / 10
    rw [hl2]
  have hcases :
      (v 2 = 3 ∧ carry v 3 = 0 ∧ carry v (V - 2) = 0) ∨
      (v 2 = 12 ∧ carry v 3 = 1 ∧ carry v (V - 2) = 1) := by
    have hhcases : carry v (V - 2) = 0 ∨ carry v (V - 2) = 1 := by omega
    rcases hhcases with hzero | hone
    · left
      have hv2 : v 2 = 3 := by omega
      exact ⟨hv2, by omega, hzero⟩
    · right
      have hv2 : v 2 = 12 := by omega
      exact ⟨hv2, by omega, hone⟩
  have hd2 :
      extended v V (V - 3) =
        (v 2 + carry v (V - 3)) % 10 := by
    have h := folded_delay_update v V 2 hi2 hv.2.2.2.1
    simpa only [ix2] using h
  have he3 :
      nextColumns v V 3 =
        (v 3 + carry v 3) % 10 + (v 2 + carry v (V - 3)) % 10 := by
    have h := folded_emission_overflow v V 3 hi3 hg
    simpa only [hd2] using h
  have hu3bound : nextColumns v V 3 ≤ 13 := by
    rcases hcases with hfirst | hsecond
    · have hv2 := hfirst.1
      rw [hv2] at he3
      omega
    · have hv2 := hsecond.1
      rw [hv2] at he3
      omega
  have hu3 : nextColumns v V 3 = 9 := by
    rcases h3 with hnine | heighteen
    · exact hnine
    · omega
  exact ⟨hu1, hu2, hu3, hv0, hv1, hl1, hl2, hh1eq, hcases⟩

#print axioms growing_ten_five_zero_impossible
#print axioms all_clock_ten_fourteen_nine_eighteen_impossible
#print axioms growing_outer_ten_eight_prefix_restriction

end P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
