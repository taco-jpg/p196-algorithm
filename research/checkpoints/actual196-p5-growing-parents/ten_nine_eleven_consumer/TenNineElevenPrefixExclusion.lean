import P196.Direct196Nongrowth.TenZeroNineThirdGrowingBound
import P196.Direct196Nongrowth.TenNineElevenFirstThreeInverse
import P5AllTimePrefix196

namespace P196.Direct196Nongrowth.TenNineElevenPrefixExclusion

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

/-- The same supplied canonical predecessor has prefix [5,4,15]. The accepted
actual-orbit nongrowth theorem supplies the complete map and width equality;
the new first-three inverse supplies all six correlated fringe carries. -/
theorem canonical_ten_nine_eleven_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L)
    (hPrefix : Prefix (columnSum l L) L 10 9 11) :
    4 ≤ L ∧ 4 ≤ M ∧ carry (columnSum m M) M = 0 ∧ M = L ∧
      nextWidth (columnSum m M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) ∧
      Prefix (columnSum m M) M 5 4 15 ∧
      carry (columnSum m M) 1 = 0 ∧ carry (columnSum m M) 2 = 0 ∧
      carry (columnSum m M) 3 = 1 ∧
      backCarry (columnSum m M) M 1 = 0 ∧
      backCarry (columnSum m M) M 2 = 1 ∧
      backCarry (columnSum m M) M 3 = 1 := by
  obtain ⟨hL4, hM4, hNG, hML, hWidth, hMap⟩ :=
    TenZeroNineThirdGrowingBound.numeric_ten_zero_nine_eleven_nongrowing
      n t hn ht m l M L hm hl hPrefix.1
      ⟨hPrefix.2.1, Or.inr hPrefix.2.2.1, hPrefix.2.2.2⟩
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) m M hm
  have hOut : Prefix (nextColumns (columnSum m M) M)
      (nextWidth (columnSum m M) M) 10 9 11 :=
    ⟨by omega, (hMap 0 (by omega)).trans hPrefix.2.1,
      (hMap 1 (by omega)).trans hPrefix.2.2.1,
      (hMap 2 (by omega)).trans hPrefix.2.2.2⟩
  have hParent := TenNineElevenFirstThreeInverse.raw_nongrowing_ten_nine_eleven_inverse
    (columnSum m M) M hmA hNG hOut
  exact ⟨hL4, hM4, hNG, hML, hWidth, hMap, hParent⟩

/-- The whole [10,9,11] prefix is excluded after age6 for every positive seed. -/
theorem numeric_after_six_no_ten_nine_eleven
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (l : Nat → Nat) (L : Nat) (hl : Canonical (orbit n t) l L) :
    ¬ Prefix (columnSum l L) L 10 9 11 := by
  intro hPrefix
  obtain ⟨m, M, hm⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  obtain ⟨_, _, _, _, _, _, hSource, _⟩ := canonical_ten_nine_eleven_parents
    n t hn (by omega) m l M L hm hl hPrefix
  exact FirstThreePrefixExclusion.numeric_after_five_no_five_four_fifteen
    n (t - 1) hn (by omega) m M hm hSource

/-- The entire [10,9,11] prefix is absent at every age of the literal196 orbit.
The zero-age case uses the accepted width bound, without evaluating any orbit. -/
theorem decimal196_all_time_no_ten_nine_eleven
    (t : Nat) (l : Nat → Nat) (L : Nat)
    (hl : Canonical (orbit 196 t) l L) :
    ¬ Prefix (columnSum l L) L 10 9 11 := by
  intro hPrefix
  by_cases ht : 1 ≤ t
  · obtain ⟨m, M, hm⟩ := canonical_exists (orbit 196 (t - 1))
      (orbit_positive 196 (by decide) (t - 1))
    obtain ⟨_, _, _, _, _, _, hSource, _⟩ := canonical_ten_nine_eleven_parents
      196 t (by decide) ht m l M L hm hl hPrefix
    exact P5AllTimePrefix196.decimal196_all_time_no_five_four_fifteen
      (t - 1) m M hm hSource
  · obtain ⟨e, W, he, _, hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
    have hWL : W = L :=
      (canonical_columns_agree (orbit 196 t) e l W L he hl).1
    have hlA := NormalizationBridge.canonical_admissible (orbit 196 t) l L hl
    have hL5 := prefix_width_ge_five (columnSum l L) L 10 9 11
      hlA hPrefix (by decide) (by decide)
    omega

#print axioms canonical_ten_nine_eleven_parents
#print axioms numeric_after_six_no_ten_nine_eleven
#print axioms decimal196_all_time_no_ten_nine_eleven

end P196.Direct196Nongrowth.TenNineElevenPrefixExclusion
