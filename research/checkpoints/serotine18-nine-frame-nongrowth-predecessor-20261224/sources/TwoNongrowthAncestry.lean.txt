import P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix

/-! Source-only two-ancestor obstruction, reusing the existing overflow2
bound and even-column inverse. No restriction is imposed on ancestor widths. -/
namespace P196.Actual196NongrowthAdjacency.TwoNongrowthAncestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def CoarsePrefix (t : Nat → Nat) (N : Nat) : Prop :=
  3 ≤ N ∧ t 0 = 2 ∧ (t 1 = 12 ∨ t 1 = 14) ∧ t 2 ≤ 7

/-- Every predecessor of this coarse prefix is nongrowth and has the
forbidden outer-one prefix. The incoming high carry at column2 is retained. -/
theorem coarse_prefix_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : CoarsePrefix (nextColumns q L) (nextWidth q L)) :
    3 ≤ L ∧ carry q L = 0 ∧ q 0 = 1 ∧ 6 ≤ q 1 ∧ q 2 ≤ 3 := by
  have hN := hp.1
  have hL2 : 2 ≤ L := by
    unfold nextWidth at hN
    split at hN <;> omega
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 := by
    by_cases hc0 : carry q L = 0
    · exact hc0
    · have hg : carry q L = 1 := by omega
      have hsmall := overflow_outer_two_second_le_eleven q L ha hL2 hg hp.2.1
      rcases hp.2.2.1 with h | h <;> omega
  have hw : nextWidth q L = L := by simp [nextWidth, hc]
  have hL : 3 ≤ L := by simpa only [hw] using hp.1
  have h0 := even_no_overflow_inverse q L 0 1 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have h1 : 6 ≤ q 1 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 := by
    rcases hp.2.2.1 with ht | ht
    · have h := even_no_overflow_inverse q L 1 6 ha (by omega) hc h0.2.1
        (by simpa only [Nat.sub_zero] using h0.2.2) ht
      refine ⟨by omega, h.2.1, ?_⟩
      simpa only [show L-1-1 = L-2 by omega] using h.2.2
    · have h := even_no_overflow_inverse q L 1 7 ha (by omega) hc h0.2.1
        (by simpa only [Nat.sub_zero] using h0.2.2) ht
      refine ⟨by omega, h.2.1, ?_⟩
      simpa only [show L-1-1 = L-2 by omega] using h.2.2
  have ht := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have he := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  have hinner := carry_bounded q L ha.2.2.1 (L-1-2) (by omega)
  have hcoeff := ha.2.2.1 2 (by omega)
  have hout := hp.2.2.2
  rw [h1.2.1] at he
  rw [h1.2.2] at ht
  refine ⟨hL, hc, h0.1, h1.1, ?_⟩
  omega

/-- Both predecessor widths are the original actual widths. -/
theorem no_two_step_coarse_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    ¬ CoarsePrefix (iterPairs q L 2).2 (iterPairs q L 2).1 := by
  intro hp
  have hu := NormalizationBridge.admissible_next q L ha
  have hi := coarse_prefix_inverse (nextColumns q L) (nextWidth q L) hu hp
  have hb := IncomingPredecessorPrefix.output_outer_one_next_bound q L ha
    hi.1 hi.2.2.1
  have hfirst := hi.2.2.2.1
  have hsecond := hi.2.2.2.2
  omega

theorem numeric_two_step_coarse_prefix_impossible (n : Nat) (hn : 0 < n)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n 2) d L)
    (hp : CoarsePrefix (columnSum d L) L) : False := by
  obtain ⟨e, W, he⟩ := canonical_exists n hn
  let q := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation n e q W 2 he (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (orbit n 2) f d
    (iterPairs q W 2).1 L hf hd
  have hagree (i : Nat) (hi : i < (iterPairs q W 2).1) :
      (iterPairs q W 2).2 i = columnSum d L i :=
    (hrep i hi).symm.trans (hcols i hi)
  apply no_two_step_coarse_prefix q W ha
  refine ⟨by have := hp.1; omega, ?_, ?_, ?_⟩
  · rw [hagree 0 (by have := hp.1; omega)]
    exact hp.2.1
  · rw [hagree 1 (by have := hp.1; omega)]
    exact hp.2.2.1
  · rw [hagree 2 (by have := hp.1; omega)]
    exact hp.2.2.2

theorem numeric_after_two_coarse_prefix_impossible (n t : Nat)
    (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L)
    (hp : CoarsePrefix (columnSum d L) L) : False := by
  have hs : t-2+2 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-2) 2
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-2)) 2) d L := by
    rw [← he]
    exact hd
  exact numeric_two_step_coarse_prefix_impossible (orbit n (t-2))
    (orbit_positive n hn _) d L hcan hp

#print axioms coarse_prefix_inverse
#print axioms no_two_step_coarse_prefix
#print axioms numeric_two_step_coarse_prefix_impossible
#print axioms numeric_after_two_coarse_prefix_impossible
end P196.Actual196NongrowthAdjacency.TwoNongrowthAncestry
