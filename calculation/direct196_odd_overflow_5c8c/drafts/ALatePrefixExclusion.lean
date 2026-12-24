import P196.Direct196Overflow.AOddSourceExclusion
import P196.Direct196Overflow.AOddSourcePrefix
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
Late exclusions for three paired columns of the same ordinary 196 orbit.
The [7,7,4] exclusion is independent of source-width parity, a complete
target word, a palindrome, and a first-hit assumption. Its actual incoming
row is constrained by the existing FwdW3 certificate and by five earlier
ordinary images. The [14,14,9] exclusion uses one further actual predecessor.
No claim is made about the distinct [14,14,0] alternative.
-/
namespace Direct196Overflow.ALatePrefixExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Agent107.FoldedTransducer

set_option autoImplicit false
set_option Elab.async false

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0, q 1, q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem actual_width_six (t L : Nat) (d : Nat → Nat)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d L) :
    6 ≤ L := by
  obtain ⟨e, W, he, hlo, _⟩ := numeric196_width_bounds t
  have hwidth :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hcan he).1
  omega

/-- Every canonical actual 196 row at time at least101 avoids paired
prefix [7,7,4]. No parity, final-carry, palindrome, or first-hit premise
is assumed. All three physical transducer steps use its same predecessor. -/
theorem actual_774_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,7,4]) : False := by
  have hL : 6 ≤ L := actual_width_six t L d (by omega) hcan
  obtain ⟨f, K, hf, hW, hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hK : 6 ≤ K := actual_width_six (t - 1) K f (by omega) hf
  let q := columnSum f K
  change ∀ i, i < L → nextColumns q K i = columnSum d L i at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ hf
  have hvalues : columnSum d L 0 = 7 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 4 := by
    simpa only [prefix_three, List.cons.injEq, and_true] using hp
  have he0 : nextColumns q K 0 = 7 := (hcols 0 (by omega)).trans hvalues.1
  have he1 : nextColumns q K 1 = 7 := (hcols 1 (by omega)).trans hvalues.2.1
  have he2 : nextColumns q K 2 = 4 := (hcols 2 (by omega)).trans hvalues.2.2
  have hg : DecimalDigits.carry q K = 1 :=
    ANongrowthEntry.actual_sevens_successor_overflow (t - 1) K f
      (by omega) (by omega) hf he0 he1
  have hinit : actualState K q 0 = initial 1 := by
    rw [actual_initial K q ha, hg]
  have htr0 := actual_transition K q ha 0 (by omega)
  rw [hinit] at htr0
  have htr1 := actual_transition K q ha 1 (by omega)
  have htr2 := actual_transition K q ha 2 (by omega)
  have ho0 : emit (initial 1) (q 0) (actualState K q 1).high = 7 := by
    rw [← hinit]
    exact (actual_emit_overflow K q 0 (by omega) hg).trans he0
  have ho1 : emit (actualState K q 1) (q 1)
      (actualState K q 2).high = 7 :=
    (actual_emit_overflow K q 1 (by omega) hg).trans he1
  have ho2 : emit (actualState K q 2) (q 2)
      (actualState K q 3).high = 4 :=
    (actual_emit_overflow K q 2 (by omega) hg).trans he2
  have hcases := AOddSourcePrefix.three_transition_prefix
    (q 0) (q 1) (q 2) (actualState K q 1)
    (actualState K q 2) (actualState K q 3)
    htr0 htr1 htr2 ho0 ho1 ho2
  have hguard :=
    (ForwardPrefix.late_prefix_mem (t - 1) K f hf (by omega)).2
  change Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3) at hguard
  rw [prefix_three] at hguard
  unfold Agent124.Forward.Mem at hguard
  rcases hcases with hbad | hbad | hgood
  · rw [hbad, AOddSourcePrefix.excluded_1604] at hguard
    exact Bool.false_ne_true hguard
  · rw [hbad, AOddSourcePrefix.excluded_16013] at hguard
    exact Bool.false_ne_true hguard
  · exact AOddSourceExclusion.actual_16913_impossible (t - 1) K f
      (by omega) (by omega) hf (by simpa only [prefix_three] using hgood)

/-- For any admissible physical paired row with at least three columns,
emitted prefix [14,14,9] forces nongrowth and source prefix [7,7,4].
The quotient equations retain the three actual reflected carry ports. -/
theorem fourteens_nine_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : wordPrefix (nextColumns q L) 3 = [14,14,9]) :
    DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = [7,7,4] := by
  have hvalues : nextColumns q L 0 = 14 ∧
      nextColumns q L 1 = 14 ∧ nextColumns q L 2 = 9 := by
    simpa only [prefix_three, List.cons.injEq, and_true] using hp
  rcases hvalues with ⟨hv0, hv1, hv2⟩
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hc1 : DecimalDigits.carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rfl
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hg : DecimalDigits.carry q L = 0 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · exact hz
    · have hyes : DecimalDigits.carry q L = 1 := by omega
      have houter := next_column_overflow_outer q L ha.1 hyes
      rw [hv0, hc1] at houter
      omega
  have hport0 := folded_carry_transition q L 0 (by omega) ha.2.2.2.1
  have hport1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have hport2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have hout0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hg
  have hout1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have hout2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hi1 : L - 1 - 1 = L - 2 := by omega
  have hi2 : L - 1 - 2 = L - 3 := by omega
  simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, Nat.reduceAdd,
    hi1, hi2, hc0, hg, hv0, hv1, hv2] at
    hport0 hport1 hport2 hout0 hout1 hout2
  have hb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hcoeff : q 0 = 7 ∧ q 1 = 7 ∧ q 2 = 4 := by omega
  refine ⟨hg, ?_⟩
  simp only [prefix_three, hcoeff.1, hcoeff.2.1, hcoeff.2.2]

/-- Every canonical actual 196 row at time at least102 avoids paired
prefix [14,14,9]. Its preceding actual row would have the forbidden
[7,7,4] prefix. The separate [14,14,0] case is not excluded here. -/
theorem actual_14149_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,14,9]) : False := by
  have hL : 6 ≤ L := actual_width_six t L d (by omega) hcan
  obtain ⟨f, K, hf, hW, hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hK : 6 ≤ K := actual_width_six (t - 1) K f (by omega) hf
  let q := columnSum f K
  change ∀ i, i < L → nextColumns q K i = columnSum d L i at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ hf
  have houtput : wordPrefix (nextColumns q K) 3 = [14,14,9] := by
    rw [prefix_three] at hp ⊢
    rw [hcols 0 (by omega), hcols 1 (by omega), hcols 2 (by omega)]
    exact hp
  have hsource := (fourteens_nine_source q K ha (by omega) houtput).2
  exact actual_774_impossible (t - 1) K f (by omega) hf hsource

#print axioms actual_774_impossible
#print axioms fourteens_nine_source
#print axioms actual_14149_impossible

end Direct196Overflow.ALatePrefixExclusion
