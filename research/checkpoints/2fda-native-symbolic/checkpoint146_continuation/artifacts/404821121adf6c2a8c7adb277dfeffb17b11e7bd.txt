import P196.Direct196Overflow.ZeroGapBImageWidth
import P196.Direct196Overflow.ZeroGapBSecond

/-! The actual second predecessor of the B family. The target begins [5,15],
which forces zero actual carry before any fitting-prefix projection. -/
namespace Direct196Overflow.ZeroGapBSecondActual
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Agent124.PrefixK
set_option Elab.async false

/-- The second column of an actual overflow image exceeds the first by at
most nine, using the same actual backward carry. -/
theorem overflow_front_bound (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hone : DecimalDigits.carry q L = 1) :
    nextColumns q L 1 ≤ nextColumns q L 0 + 9 := by
  have he0 := folded_emission_overflow q L 0 ha.1 hone
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hone,
    hc0, Nat.add_zero] at he0
  have he1 := folded_emission_overflow q L 1 (by omega) hone
  have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero] at hd
  rw [hd] at he1
  have hq := ha.2.2.1 0 ha.1
  have hback := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hlow : (q 1 + DecimalDigits.carry q 1) % 10 < 10 :=
    Nat.mod_lt _ (by decide)
  omega


theorem front_jump_no_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hjump : nextColumns q L 0 + 9 < nextColumns q L 1) :
    DecimalDigits.carry q L = 0 := by
  by_cases hc : DecimalDigits.carry q L = 0
  · exact hc
  · have hb := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have hone : DecimalDigits.carry q L = 1 := by omega
    have he := overflow_front_bound q L ha hL hone
    omega

/-- An actual image beginning [5,15] cannot be produced with final carry one. -/
theorem front_no_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 15) :
    DecimalDigits.carry q L = 0 :=
  front_jump_no_overflow q L ha hL (by omega)

/-- Bind the existing second symbolic inverse to the actual zero-carry image. -/
theorem actual_pair_image (q : Nat → Nat) (L m : Nat)
    (ha : Admissible L q) (hfit : m + 4 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) (m + 4) = ZeroGapB.source m) :
    DecimalDigits.carry q L = 0 ∧
      ∃ w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11,
        wordPrefix q (m + 4) = 2 :: 17 :: w := by
  have hwidth := nextWidth_le_succ q L
  have h0 : nextColumns q L 0 = 5 := by
    simpa [ZeroGapB.source] using
      ZeroGapBWhole.prefix_value (nextColumns q L) (m + 4)
        (ZeroGapB.source m) hp 0 (by omega)
  have h1 : nextColumns q L 1 = 15 := by
    simpa [ZeroGapB.source] using
      ZeroGapBWhole.prefix_value (nextColumns q L) (m + 4)
        (ZeroGapB.source m) hp 1 (by omega)
  have hc := front_no_overflow q L ha (by omega) h0 h1
  have hw : m + 4 ≤ L := by simpa [nextWidth, hc] using hfit
  have hactual := actual_longCompatible q L (m + 4) ha (by omega) hw
  rw [hp] at hactual
  exact ⟨hc, (ZeroGapBSecond.compatible m (wordPrefix q (m + 4))).mp hactual⟩

/-- The canonical ordinary predecessor of a current S prefix has the same
width, zero actual carry, and belongs to the exact second-inverse language. -/
theorem previous_source_prefix (t L m : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hfit : m + 4 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.source m) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      ∃ w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11,
        wordPrefix (columnSum e L) (m + 4) = 2 :: 17 :: w := by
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
  obtain ⟨hc,hs⟩ := actual_pair_image q K m ha hfitNext (hprefix.trans hp)
  have hK : K = L := by simpa [nextWidth,hc] using hW
  subst K
  exact ⟨e,hprev,hc,hs⟩

/-- Both preceding canonical words of an actual B prefix remain at the
current width. The finite-state language belongs to time t-2 itself. -/
theorem previous_two_B_prefixes (t L m b : Nat) (d : Nat → Nat)
    (ht : 1 < t) (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hfit : m + 4 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    b = 11 ∧ ∃ e f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
      (∃ w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11,
        wordPrefix (columnSum f L) (m + 4) = 2 :: 17 :: w) ∧
      ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L) := by
  obtain ⟨hb',e,he,hce,hpe,hwidth⟩ :=
    ZeroGapBImageWidth.previous_B_prefix t L m b d (by omega) hcan hb hfit hp
  obtain ⟨f,hf,hcf,hlang⟩ :=
    previous_source_prefix (t - 1) L m e (by omega) he hfit hpe
  have htime : (t - 1) - 1 = t - 2 := by omega
  rw [htime] at hf
  exact ⟨hb',e,f,he,hf,hce,hcf,hpe,hlang,hwidth⟩

#print axioms overflow_front_bound
#print axioms front_jump_no_overflow
#print axioms front_no_overflow
#print axioms actual_pair_image
#print axioms previous_source_prefix
#print axioms previous_two_B_prefixes

end Direct196Overflow.ZeroGapBSecondActual
