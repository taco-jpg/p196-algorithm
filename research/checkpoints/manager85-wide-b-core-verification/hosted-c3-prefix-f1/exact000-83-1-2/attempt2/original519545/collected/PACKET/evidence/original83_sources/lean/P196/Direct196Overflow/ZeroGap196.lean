import P196.Direct196Overflow.ZeroGapCoverage
import P196.Direct196Overflow.ZeroGapBWhole

/-!
# Actual196 source binding for the B zero-gap branch

The previous word is obtained from the actual positive-time ordinary orbit.
The accepted representation_next theorem and canonical uniqueness identify
its pair-sum successor with the independently given current canonical word.
An arbitrary admissible current word is never assumed to have a predecessor.
-/
namespace Direct196Overflow.ZeroGap196

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Agent124.PrefixK

set_option Elab.async false

/-- A B prefix at a positive actual196 time has follower11 and an actual
previous canonical word at the same width with the forced S prefix. -/
theorem previous_B_prefix (t L m b : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hfit : m + 4 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    b = 11 ∧ ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
      ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 6 ≤ L) := by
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
  have hfitNext : m + 4 ≤ nextWidth q K := by omega
  have hproject := projectK_congr (m + 4) (nextColumns q K) (columnSum d L) L hcols
  have hprefix : wordPrefix (nextColumns q K) (m + 4) =
      wordPrefix (columnSum d L) (m + 4) := by
    simpa only [projectK_long (m + 4) (nextColumns q K) L hfit,
      projectK_long (m + 4) (columnSum d L) L hfit] using hproject
  have hpNext := hprefix.trans hp
  obtain ⟨rfl,hcarry,hsource⟩ :=
    ZeroGapBActual.actual_pair_image q K m b ha hfitNext hb hpNext
  have hwhole := ZeroGapBWhole.actual_image_dichotomy q K m ha hfitNext hpNext
  have hK : K = L := by
    simpa [nextWidth,hcarry] using hW
  subst K
  refine ⟨rfl,e,hprev,hcarry,hsource,?_⟩
  simpa only [hW] using hwhole

/-- Complete actual196 overflow coverage with the B branch bound to its
actual previous orbit word. The unresolved A branch remains unchanged. -/
theorem actual_overflow_gap_coverage (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat, Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 6 ≤ L)) := by
  have ht100 : ¬ t + 1 ≤ 100 := fun h =>
    no_palindrome_through_100 (t + 1) h hpal
  have ht : 0 < t := by omega
  rcases ZeroGapCoverage.actual_overflow_gap_coverage t L d hcan hc hpal with
    hA | hB
  · exact Or.inl hA
  · obtain ⟨m,b,hm,hb,hfit,hprefix⟩ := hB
    obtain ⟨rfl,hprev⟩ := previous_B_prefix t L m b d ht hcan hb hfit hprefix
    exact Or.inr ⟨m,hm,hfit,hprefix,hprev⟩

#print axioms previous_B_prefix
#print axioms actual_overflow_gap_coverage

end Direct196Overflow.ZeroGap196

