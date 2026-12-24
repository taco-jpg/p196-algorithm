import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! The first transition of a genuine three-step history ending in (11,7)
cannot grow. This supplies a necessary earlier-clock restriction for the
surviving100 arm of the actual196 incoming119 classification.
All physical rows and the width-one case are retained. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem eleven_width (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (h0 : q 0 = 11) : 2 ≤ L := by
  by_cases h : 2 ≤ L
  · exact h
  · have hp := ha.1
    have hL : L = 1 := by omega
    have hc := ha.2.2.2.2 0 (by omega) (by omega)
    rw [h0] at hc
    omega

private theorem last_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 11) (h1 : nextColumns q L 1 = 7) :
    carry q L = 0 ∧ 2 ≤ L ∧ q 0 = 5 ∧ q 1 = 13 := by
  have hc : carry q L = 0 := by
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have ho := next_column_overflow_outer q L ha.1 hg
      have hlow : carry q 1 = q 0 / 10 := by simp [carry]
      omega
  have hL : 2 ≤ L := by
    simpa only [nextWidth, hc, if_true] using hN
  have hq0 := ha.2.2.1 0 ha.1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hz : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hz] at ht0 he0
  rw [hc] at ht0
  rw [h0] at he0
  have hh0 : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [hh0.2.2] at ht1
  rw [hh0.2.1, h1] at he1
  exact ⟨hc, hL, hh0.1, by omega⟩

private theorem middle_nongrowth_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (hc : carry q L = 0)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 13) :
    2 ≤ L ∧ q 0 = 2 ∧ q 1 = 16 := by
  have hL : 2 ≤ L := by
    simpa only [nextWidth, hc, if_true] using hN
  have hq0 := ha.2.2.1 0 ha.1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hz : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hz] at ht0 he0
  rw [hc] at ht0
  rw [h0] at he0
  have hh0 : q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [hh0.2.2] at ht1
  rw [hh0.2.1, h1] at he1
  exact ⟨hL, hh0.1, by omega⟩

/-- The earliest carry belongs to the SAME actual three-step history.
No prior clock, width lower bound, or independent predecessor is assumed. -/
theorem three_step_head117_initial_nongrowth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (h0 : (iterPairs q L 3).2 0 = 11)
    (h1 : (iterPairs q L 3).2 1 = 7) : carry q L = 0 := by
  let T := iterPairs q L 1
  let R := iterPairs q L 2
  let Q := iterPairs q L 3
  have haT : Admissible T.1 T.2 := iterPairs_admissible q L 1 ha
  have haR : Admissible R.1 R.2 := iterPairs_admissible q L 2 ha
  have haQ : Admissible Q.1 Q.2 := iterPairs_admissible q L 3 ha
  have hN : 2 ≤ Q.1 := eleven_width Q.2 Q.1 haQ h0
  obtain ⟨cr, hRw, hr0, hr1⟩ := last_inverse R.2 R.1 haR hN h0 h1
  by_cases cu : carry q L = 0
  · exact cu
  · have ub := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have cu1 : carry q L = 1 := by omega
    have uouter := next_column_overflow_outer q L ha.1 cu1
    change T.2 0 + 10 * carry q 1 = q 0 + 1 at uouter
    have ulow : carry q 1 = q 0 / 10 := by simp [carry]
    have uh := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    have ulast := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
    simp only [Nat.sub_zero] at ulast
    rw [cu1] at ulast
    have hThead : T.2 0 ≤ 10 := by omega
    have ct : carry T.2 T.1 = 0 := by
      by_cases hz : carry T.2 T.1 = 0
      · exact hz
      · have tb := carry_bounded T.2 T.1 haT.2.2.1 T.1 (Nat.le_refl T.1)
        have ct1 : carry T.2 T.1 = 1 := by omega
        have th := carry_bounded T.2 T.1 haT.2.2.1 (T.1-1) (by omega)
        have tlast := (folded_carry_transition T.2 T.1 0 haT.1 haT.2.2.2.1).2
        simp only [Nat.sub_zero] at tlast
        rw [ct1] at tlast
        have touter := next_column_overflow_outer T.2 T.1 haT.1 ct1
        change R.2 0 + 10 * carry T.2 1 = T.2 0 + 1 at touter
        have tlow : carry T.2 1 = T.2 0 / 10 := by simp [carry]
        rw [hr0] at touter
        omega
    obtain ⟨hTw, ht0, ht1⟩ :=
      middle_nongrowth_inverse T.2 T.1 haT hRw ct hr0 hr1
    have hu0 : q 0 = 11 := by omega
    have hL : 2 ≤ L := by
      by_cases h : 2 ≤ L
      · exact h
      · have hp := ha.1
        have hLone : L = 1 := by omega
        have hc := ha.2.2.2.2 0 (by omega) (by omega)
        rw [hu0] at hc
        omega
    have bound := overflow_outer_two_second_le_eleven q L ha hL cu1 ht0
    change T.2 1 ≤ 11 at bound
    omega

/-- Independently supplied canonical final digits are tied to the original
three-step orbit by uniqueness only on the physical columns. -/
theorem canonical_head117_three_step_initial_nongrowth
    (n : Nat) (d e : Nat → Nat) (L N : Nat)
    (hd : Canonical n d L) (he : Canonical (orbit n 3) e N)
    (h0 : columnSum e N 0 = 11) (h1 : columnSum e N 1 = 7) :
    carry (columnSum d L) L = 0 := by
  let q := columnSum d L
  have ha : Admissible L q := NormalizationBridge.canonical_admissible n d L hd
  have hae : Admissible N (columnSum e N) :=
    NormalizationBridge.canonical_admissible (orbit n 3) e N he
  have hN := eleven_width (columnSum e N) N hae h0
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation n d q L 3 hd (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (orbit n 3)
    f e (iterPairs q L 3).1 N hf he
  have hagree (i : Nat) (hi : i < N) :
      (iterPairs q L 3).2 i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  apply three_step_head117_initial_nongrowth q L ha
  · rw [hagree 0 (by omega), h0]
  · rw [hagree 1 (by omega), h1]

/-- Every supplied canonical predecessor at the SAME actual196 time t-3
has zero terminal carry when the final row at t has head(11,7). -/
theorem actual196_head117_prior_first_nongrowth
    (t : Nat) (d : Nat → Nat) (L : Nat) (ht : 3 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 11) (h1 : columnSum d L 1 = 7) :
    ∀ (u : Nat → Nat) (A : Nat),
      Canonical (orbit 196 (t-3)) u A →
      carry (columnSum u A) A = 0 := by
  intro u A hu
  have horbit : orbit (orbit 196 (t-3)) 3 = orbit 196 t := by
    calc
      orbit (orbit 196 (t-3)) 3 = orbit 196 ((t-3)+3) :=
        (LychrelCertificates.orbit_add 196 (t-3) 3).symm
      _ = orbit 196 t := congrArg (orbit 196) (by omega)
  have hend : Canonical (orbit (orbit 196 (t-3)) 3) d L := by
    rw [horbit]
    exact hd
  exact canonical_head117_three_step_initial_nongrowth
    (orbit 196 (t-3)) u d A L hu hend h0 h1

#print axioms three_step_head117_initial_nongrowth
#print axioms canonical_head117_three_step_initial_nongrowth
#print axioms actual196_head117_prior_first_nongrowth
end P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth
