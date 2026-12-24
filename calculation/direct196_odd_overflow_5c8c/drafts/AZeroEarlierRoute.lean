import P196.Direct196Overflow.ZeroGapASecondActual
import P196.X07AdaptiveZeros.TwoPredecessorLanguage
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
One further actual predecessor of the remaining A zero-run history.
The image16 followed by n+1 nines forces a nongrowth source beginning8,4.
Its remaining interval uses the already verified NeutralRunInverse.Route,
with both endpoint states computed from the same complete carry stream.
No neutral transducer, inverse census, or numerical orbit is reconstructed.
-/
namespace Direct196Overflow.AZeroEarlierRoute

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage

set_option autoImplicit false
set_option Elab.async false

/-- The image boundary16,9 fixes the actual source boundary and both
ports entering its remaining neutral interval. -/
theorem sixteen_nine_boundary (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (h0 : nextColumns q L 0 = 16)
    (h1 : nextColumns q L 1 = 9) :
    DecimalDigits.carry q L = 0 ∧ q 0 = 8 ∧ q 1 = 4 ∧
      DecimalDigits.carry q 2 = 0 ∧
      DecimalDigits.carry q (L - 2) = 1 := by
  have hq0 := ha.2.2.1 0 (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hbL := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hh1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  have hlow1 : DecimalDigits.carry q 1 = q 0 / 10 := by
    simp only [DecimalDigits.carry,Nat.add_zero]
  have hg : DecimalDigits.carry q L = 0 := by
    by_cases hz : DecimalDigits.carry q L = 0
    · exact hz
    · have hone : DecimalDigits.carry q L = 1 := by omega
      have he := next_column_overflow_outer q L ha.1 hone
      rw [h0,hlow1] at he
      have hdiv : q 0 / 10 = 0 ∨ q 0 / 10 = 1 := by omega
      rcases hdiv with hzero | hone
      · rw [hzero] at he
        omega
      · rw [hone] at he
        omega
  have htop := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,hg] at htop
  have hsmall0 : q 0 < 10 := by omega
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    rw [hlow1]
    exact Nat.div_eq_of_lt hsmall0
  have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [h0,hc0,hc1,hg,Nat.sub_zero,Nat.zero_add,Nat.add_zero,
    Nat.mul_zero,Nat.reduceAdd] at he0
  have hv0 : q 0 = 8 := by omega
  have hh10 : DecimalDigits.carry q (L - 1) = 0 := by omega
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [show L - 1 - 1 = L - 2 by omega,hh10] at hp1
  have hsmall1 : q 1 < 10 := by omega
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1 + DecimalDigits.carry q 1) / 10 = 0
    rw [hc1,Nat.add_zero]
    exact Nat.div_eq_of_lt hsmall1
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  simp only [h1,hc1,hc2,hh10,
    show L - 1 - 1 = L - 2 by omega,Nat.reduceAdd,Nat.add_zero,
    Nat.zero_add,Nat.mul_zero] at he1
  have hv1 : q 1 = 4 := by omega
  have hh21 : DecimalDigits.carry q (L - 2) = 1 := by omega
  exact ⟨hg,hv0,hv1,hc2,hh21⟩

/-- The entire n-column interval reuses the existing neutral grammar.
The final ports are actual carries, not independently chosen bits. -/
theorem sixteen_nine_run_source (q : Nat → Nat) (L n : Nat)
    (ha : Admissible L q) (hfit : n + 2 ≤ L)
    (h0 : nextColumns q L 0 = 16)
    (hnine : ∀ j, j < n + 1 → nextColumns q L (j + 1) = 9) :
    DecimalDigits.carry q L = 0 ∧ q 0 = 8 ∧ q 1 = 4 ∧
      Route 1 (interval q 2 n)
        (state (DecimalDigits.carry q (2 + n))
          (DecimalDigits.carry q (L - (2 + n)))) := by
  have h1 : nextColumns q L 1 = 9 := hnine 0 (by omega)
  obtain ⟨hg,hv0,hv1,hc2,hh2⟩ :=
    sixteen_nine_boundary q L ha (by omega) h0 h1
  have hr := actual_neutral_interval_route q L 2 n ha hg (by omega)
    (by
      intro i hlo hhi
      have he := hnine (i - 1) (by omega)
      simpa only [show i - 1 + 1 = i by omega] using he)
  rw [hc2,hh2] at hr
  change Route 1 (interval q 2 n)
    (state (DecimalDigits.carry q (2 + n))
      (DecimalDigits.carry q (L - (2 + n)))) at hr
  exact ⟨hg,hv0,hv1,hr⟩

/-- The source is selected once at the SAME ordinary predecessor clock.
Its unchanged width, whole successor-column identity, and neutral route
are retained together. No first-hit or earlier-palindrome premise is used. -/
theorem previous_sixteen_nine_run (t L n : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L) (hfit : n + 2 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 16)
    (hnine : ∀ j, j < n + 1 → columnSum d L (j + 1) = 9) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      columnSum e L 0 = 8 ∧ columnSum e L 1 = 4 ∧
      Route 1 (interval (columnSum e L) 2 n)
        (state (DecimalDigits.carry (columnSum e L) (2 + n))
          (DecimalDigits.carry (columnSum e L) (L - (2 + n)))) ∧
      ∀ i, i < L →
        nextColumns (columnSum e L) L i = columnSum d L i := by
  obtain ⟨e,K,hprev,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := NormalizationBridge.canonical_admissible _ _ _ hprev
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK2 : 2 ≤ K := by omega
  have he0 : nextColumns q K 0 = 16 := (hcols 0 (by omega)).trans h0
  have he1 : nextColumns q K 1 = 9 :=
    (hcols 1 (by omega)).trans (hnine 0 (by omega))
  have hb := sixteen_nine_boundary q K ha hK2 he0 he1
  have hKL : K = L := by simpa only [nextWidth,hb.1,if_pos rfl] using hW
  subst K
  have hrun : ∀ j, j < n + 1 → nextColumns q L (j + 1) = 9 := by
    intro j hj
    exact (hcols (j + 1) (by omega)).trans (hnine j hj)
  obtain ⟨hg,hv0,hv1,hr⟩ :=
    sixteen_nine_run_source q L n ha hfit he0 hrun
  exact ⟨e,hprev,hg,hv0,hv1,hr,hcols⟩

/-- Both necessary first triples survive the unchanged saved FwdW3 tree.
This states existing-tree membership, not actual196 occurrence. -/
theorem source_prefix_lookups :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [8,4,9]) = some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [8,4,14]) = some 0 := by
  constructor <;> decide +kernel

#print axioms sixteen_nine_boundary
#print axioms sixteen_nine_run_source
#print axioms previous_sixteen_nine_run
#print axioms source_prefix_lookups

end Direct196Overflow.AZeroEarlierRoute
