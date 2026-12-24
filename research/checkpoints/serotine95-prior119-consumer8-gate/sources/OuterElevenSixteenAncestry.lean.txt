import P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory

/-! A genuine earlier predecessor excludes the head (11,16).
The same physical two-step history and every short width are retained.
The final consumer applies to any canonical representation of orbit 196 t
for t >= 2. No palindrome exclusion or P196 verdict is claimed. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The odd outer coefficient cannot be the center of a width-one row. -/
private theorem outer_eleven_width_ge_two (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (h0 : q 0 = 11) : 2 ≤ L := by
  by_cases hL : 2 ≤ L
  · exact hL
  · have hpos := ha.1
    have hLone : L = 1 := by omega
    have hc := ha.2.2.2.2 0 (by omega) (by omega)
    rw [h0] at hc
    omega

/-- Every genuine output with outer coefficient five has second coefficient
at most seventeen. The overflowing arm reuses the accepted bound fourteen. -/
theorem output_outer_five_second_le_seventeen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 5) : nextColumns q L 1 ≤ 17 := by
  by_cases hL : 2 ≤ L
  · by_cases hc : carry q L = 0
    · have hq0 := ha.2.2.1 0 ha.1
      have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
      have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
      have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
      have hz : carry q 0 = 0 := rfl
      simp only [Nat.sub_zero, Nat.zero_add, hz] at ht0 he0
      rw [hc] at ht0
      rw [h0] at he0
      have hh0 : q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by
        omega
      have hq1 := ha.2.2.1 1 (by omega)
      have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
      have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
      have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
      rw [show L-1-1 = L-2 by omega] at ht1 he1
      rw [hh0.2.2] at ht1
      rw [hh0.2.1] at he1
      omega
    · have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
      have hg : carry q L = 1 := by omega
      have hbound := overflow_outer_five_second_le_fourteen q L ha hL hg h0
      omega
  · have hpos := ha.1
    have hLone : L = 1 := by omega
    have hupper : nextWidth q L ≤ L + 1 := by
      unfold nextWidth
      split <;> omega
    have hNtwo : nextWidth q L = 2 := by omega
    have hnext := NormalizationBridge.admissible_next q L ha
    have hs := hnext.2.2.2.1 0 hnext.1
    rw [show nextWidth q L - 1 - 0 = 1 by omega, h0] at hs
    omega

/-- The literal same predecessor of (11,16) must be nongrowing and begin
(5,18). The high carry is supplied by the actual recursive transition. -/
private theorem outer_eleven_sixteen_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 11) (h1 : nextColumns q L 1 = 16) :
    carry q L = 0 ∧ 2 ≤ L ∧ q 0 = 5 ∧ q 1 = 18 := by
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
  have hh0 : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by
    omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [hh0.2.2] at ht1
  rw [hh0.2.1, h1] at he1
  exact ⟨hc, hL, hh0.1, by omega⟩

/-- No head (11,16) has two successive admissible physical predecessors.
No output-width lower bound is assumed; the odd outer coefficient supplies it. -/
theorem two_step_outer_eleven_second_ne_sixteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (h0 : (iterPairs q L 2).2 0 = 11) :
    (iterPairs q L 2).2 1 ≠ 16 := by
  intro h1
  have haT := iterPairs_admissible q L 1 ha
  have haR := iterPairs_admissible q L 2 ha
  have hN := outer_eleven_width_ge_two
    (iterPairs q L 2).2 (iterPairs q L 2).1 haR h0
  obtain ⟨hc, hL, ht0, ht1⟩ := outer_eleven_sixteen_inverse
    (iterPairs q L 1).2 (iterPairs q L 1).1 haT hN h0 h1
  have hb := output_outer_five_second_le_seventeen q L ha hL ht0
  change (iterPairs q L 1).2 1 ≤ 17 at hb
  omega

/-- At every original-196 time at least two, any supplied canonical digits
with outer pair coefficient eleven have second pair coefficient different
from sixteen. Canonical uniqueness binds the same ordinary two-step history. -/
theorem actual196_after_two_no_head_eleven_sixteen
    (t : Nat) (d : Nat → Nat) (L : Nat) (ht : 2 ≤ t)
    (hd : Canonical (orbit 196 t) d L) (h0 : columnSum d L 0 = 11) :
    columnSum d L 1 ≠ 16 := by
  let n := orbit 196 (t-2)
  have hn : 0 < n := orbit_positive 196 (by decide) (t-2)
  obtain ⟨e, W, he⟩ := canonical_exists n hn
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation n e q W 2 he (fun _ _ => rfl)
  have horbit : orbit n 2 = orbit 196 t := by
    change orbit (orbit 196 (t-2)) 2 = orbit 196 t
    calc
      orbit (orbit 196 (t-2)) 2 = orbit 196 ((t-2)+2) :=
        (LychrelCertificates.orbit_add 196 (t-2) 2).symm
      _ = orbit 196 t := congrArg (orbit 196) (by omega)
  rw [horbit] at hf
  obtain ⟨hw, hcols⟩ := canonical_columns_agree
    (orbit 196 t) f d (iterPairs q W 2).1 L hf hd
  have had : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hL := outer_eleven_width_ge_two (columnSum d L) L had h0
  have hagree (i : Nat) (hi : i < L) :
      (iterPairs q W 2).2 i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hzero : (iterPairs q W 2).2 0 = 11 := by
    rw [hagree 0 (by omega), h0]
  have hne := two_step_outer_eleven_second_ne_sixteen q W ha hzero
  intro h1
  apply hne
  rw [hagree 1 (by omega)]
  exact h1

#print axioms output_outer_five_second_le_seventeen
#print axioms two_step_outer_eleven_second_ne_sixteen
#print axioms actual196_after_two_no_head_eleven_sixteen
end P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry
