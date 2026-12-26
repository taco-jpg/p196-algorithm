import P196.Direct196Overflow.ZeroGapAImageWidth
import P196.Direct196Overflow.ZeroGapBImageWidth

/-!
# Strong actual196 zero-gap coverage with exact previous orbit words

Both alternatives retain the canonical ordinary predecessor at time t-1,
its actual zero carry, and its forced source prefix at the same width.
The width refinements use the existing actual-image theorems.
-/
namespace Direct196Overflow.ZeroGap196Strong

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Agent124.PrefixK

set_option Elab.async false

/-- Bind an A prefix to the actual preceding196 word, retaining its
follower-dependent source prefix and the strong actual-image width bounds. -/
theorem previous_A_prefix (t L m b : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hfit : m + 5 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      ((b = 0 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10) ∨
       (b = 11 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15)) ∧
      ((L = m + 6 ∧ b = 0) ∨
       (b = 0 ∧ 2 * m + 9 ≤ L) ∨
       (b = 11 ∧ 2 * m + 10 ≤ L)) := by
  obtain ⟨e,K,hprev,_,_⟩ := numeric196_width_bounds (t - 1)
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ hprev
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 (t - 1)) e q K hprev (fun _ _ => rfl)
  have htime : (t - 1) + 1 = t := by omega
  change Canonical (orbit 196 ((t - 1) + 1)) f (nextWidth q K) at hnext
  rw [htime] at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hcan
  rw [hW] at hrep hdigits
  have hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i := by
    intro i hi
    rw [← hrep i hi]
    simp only [columnSum, reflected]
    rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]
  have hfitNext : m + 5 ≤ nextWidth q K := by omega
  have hproject := projectK_congr (m + 5) (nextColumns q K) (columnSum d L) L hcols
  have hprefix : wordPrefix (nextColumns q K) (m + 5) =
      wordPrefix (columnSum d L) (m + 5) := by
    simpa only [projectK_long (m + 5) (nextColumns q K) L hfit,
      projectK_long (m + 5) (columnSum d L) L hfit] using hproject
  have hpNext := hprefix.trans hp
  obtain ⟨hcarry,hsource⟩ :=
    ZeroGapAActual.actual_pair_image q K m b ha hfitNext hb hpNext
  have hwhole :=
    ZeroGapAImageWidth.actual_image_trichotomy q K m b ha hfitNext hb hpNext
  have hK : K = L := by
    simpa [nextWidth,hcarry] using hW
  subst K
  refine ⟨e,hprev,hcarry,hsource,?_⟩
  simpa only [hW] using hwhole

/-- Every actual196 source of an overflowing palindromic successor lies
in an A or B gap family with m>=4, an exact ordinary predecessor, and the
strong actual-image width alternatives. No uniform ancestry bound is assumed. -/
theorem actual_overflow_gap_coverage (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        ((b = 0 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10) ∨
         (b = 11 ∧ wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15)) ∧
        ((L = m + 6 ∧ b = 0) ∨
         (b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L)) := by
  have ht100 : ¬ t + 1 ≤ 100 := fun h =>
    no_palindrome_through_100 (t + 1) h hpal
  have ht : 0 < t := by omega
  rcases ZeroGapCoverage.actual_overflow_gap_coverage t L d hcan hc hpal with
    hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix⟩ := hA
    have hprev := previous_A_prefix t L m b d ht hcan hb hfit hprefix
    exact Or.inl ⟨m,b,hm,hb,hfit,hprefix,hprev⟩
  · obtain ⟨m,b,hm,hb,hfit,hprefix⟩ := hB
    obtain ⟨rfl,hprev⟩ :=
      ZeroGapBImageWidth.previous_B_prefix t L m b d ht hcan hb hfit hprefix
    exact Or.inr ⟨m,hm,hfit,hprefix,hprev⟩

#print axioms previous_A_prefix
#print axioms actual_overflow_gap_coverage

end Direct196Overflow.ZeroGap196Strong
