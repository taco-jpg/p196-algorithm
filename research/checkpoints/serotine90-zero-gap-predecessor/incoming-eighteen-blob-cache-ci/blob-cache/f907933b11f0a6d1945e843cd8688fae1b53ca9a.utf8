import P196.Direct196Nongrowth.Earlier000FiveSevenFourNongrowingObstruction

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
An active[5,7,4] paired prefix after three genuine steps forces the
SAME immediate predecessor to grow. The actual196 attachment derives
the required age from accepted width bounds; it adds no age premise.
The complete growing alternative of the accepted574 inverse, exact
width and full active one-step map are retained.
-/
namespace P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncoming
open P196.Direct196Nongrowth.Earlier000FiveSevenFourNongrowingObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- The literal complete growing alternative of five_seven_four_predecessor. -/
def FiveSevenFourGrowingIncoming (q : Nat → Nat) (L : Nat) : Prop :=
    carry q L = 1 ∧ nextWidth q L = L + 1 ∧
      q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) ∧
      carry q (L - 3) ≤ 1

private theorem active_three (L i : Nat) (hL : 3 ≤ L) (hi : i ≤ 2) :
    i < L := by omega
private theorem binary_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) :
    c = 1 := by omega
private theorem width_before_five (L W : Nat)
    (hNext : W ≤ L + 1) (hW : 5 ≤ W) : 4 ≤ L := by omega
private theorem time_two (T : Nat) (hT : 3 ≤ T) : T - 3 + 2 = T - 1 := by omega
private theorem time_three (T : Nat) (hT : 3 ≤ T) : T - 3 + 3 = T := by omega
private theorem time_one (T : Nat) (hT : 3 ≤ T) : T - 1 + 1 = T := by omega
private theorem age_from_width (T Z : Nat) (hZ : 5 ≤ Z) (hBound : 2 * Z ≤ T + 7) :
    3 ≤ T := by omega
private theorem predecessor_width (W Z : Nat) (hW : Z = W + 1) (hZ : 5 ≤ Z) :
    4 ≤ W := by omega

private theorem next_width_le_succ (q : Nat → Nat) (L : Nat) :
    nextWidth q L ≤ L + 1 := by
  unfold nextWidth
  split
  · exact Nat.le_add_right L 1
  · exact Nat.le_refl (L + 1)

theorem three_step_five_seven_four_last_carry_one
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (iterPairs q L 3).2 (iterPairs q L 3).1 5 7 4) :
    carry (iterPairs q L 2).2 (iterPairs q L 2).1 = 1 := by
  have hOne := NormalizationBridge.admissible_next q L ha
  have hTwo := NormalizationBridge.admissible_next
    (nextColumns q L) (nextWidth q L) hOne
  have hThree := NormalizationBridge.admissible_next
    (iterPairs q L 2).2 (iterPairs q L 2).1 hTwo
  have hWidth3 : 5 ≤ (iterPairs q L 3).1 :=
    prefix_width_ge_five (iterPairs q L 3).2 (iterPairs q L 3).1
      5 7 4 hThree hp (by decide) (by decide)
  by_cases hc : carry (iterPairs q L 2).2 (iterPairs q L 2).1 = 0
  · have hFlatWidth : (iterPairs q L 3).1 = (iterPairs q L 2).1 := by
      change nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1 =
        (iterPairs q L 2).1
      simp only [nextWidth, hc, if_pos]
    have hWidth2 : 5 ≤ (iterPairs q L 2).1 := by
      simpa only [hFlatWidth] using hWidth3
    have hInverseC := five_seven_four_predecessor
      (iterPairs q L 2).2 (iterPairs q L 2).1 hTwo
      (Nat.le_trans (by decide : 3 ≤ 5) hWidth2)
      hp.2.1 hp.2.2.1 hp.2.2.2
    rcases hInverseC.2 with hC | hC
    · have hPrefixC :
          Prefix (iterPairs q L 2).2 (iterPairs q L 2).1 2 13 11 :=
        ⟨Nat.le_trans (by decide : 3 ≤ 5) hWidth2,
          hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1⟩
      have hWidth1Four : 4 ≤ nextWidth q L :=
        input_width_ge_four (nextColumns q L) (nextWidth q L)
          2 13 11 hOne hPrefixC (by decide) (by decide)
      have hInverseB := two_thirteen_eleven_inverse
        (nextColumns q L) (nextWidth q L) hOne
        (Nat.le_trans (by decide : 3 ≤ 4) hWidth1Four)
        hPrefixC.2.1 hPrefixC.2.2.1 hPrefixC.2.2.2
      have hFlatB := hInverseB.1
      have hFlatWidthB : (iterPairs q L 2).1 = nextWidth q L := by
        change nextWidth (nextColumns q L) (nextWidth q L) = nextWidth q L
        simp only [nextWidth, hFlatB, if_pos]
      have hWidth1 : 5 ≤ nextWidth q L := by
        simpa only [hFlatWidthB] using hWidth2
      have hWidth0 : 4 ≤ L :=
        width_before_five L (nextWidth q L) (next_width_le_succ q L) hWidth1
      exact False.elim (no_three_step_nongrowing_prefix q L ha hWidth0 hc
        hp.2.1 hp.2.2.1 hp.2.2.2)
    · exact False.elim (Nat.zero_ne_one (hc.symm.trans hC.1))
  · exact binary_nonzero _
      (carry_bounded (iterPairs q L 2).2 (iterPairs q L 2).1 hTwo.2.2.1
        (iterPairs q L 2).1 (Nat.le_refl _)) hc

private theorem prefix_of_map
    (q s : Nat → Nat) (L W : Nat) (hW : L = W)
    (hMap : ∀ i, i < W → q i = s i) (hp : Prefix s W 5 7 4) :
    Prefix q L 5 7 4 := by
  subst W
  refine ⟨hp.1, ?_, ?_, ?_⟩
  · exact (hMap 0 (active_three L 0 hp.1 (by decide))).trans hp.2.1
  · exact (hMap 1 (active_three L 1 hp.1 (by decide))).trans hp.2.2.1
  · exact (hMap 2 (active_three L 2 hp.1 (Nat.le_refl 2))).trans hp.2.2.2

theorem numeric_three_step_five_seven_four_incoming_grows
    (n W Z : Nat) (p d : Nat → Nat) (hn : 0 < n)
    (hp : Canonical (orbit n 2) p W)
    (hd : Canonical (orbit n 3) d Z)
    (hPrefix : Prefix (columnSum d Z) Z 5 7 4) :
    carry (columnSum p W) W = 1 := by
  obtain ⟨e, L, he⟩ := canonical_exists n hn
  let q := columnSum e L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible n e L he
  obtain ⟨f, hf, hRep3⟩ :=
    iterPairs_representation n e q L 3 he (fun _ _ => rfl)
  obtain ⟨hWidth3, hCols3⟩ := canonical_columns_agree
    (orbit n 3) f d (iterPairs q L 3).1 Z hf hd
  have hPrefix3 : Prefix (iterPairs q L 3).2 (iterPairs q L 3).1 5 7 4 := by
    apply prefix_of_map (iterPairs q L 3).2 (columnSum d Z)
      (iterPairs q L 3).1 Z hWidth3 ?_ hPrefix
    intro i hi
    have hi' : i < (iterPairs q L 3).1 := hWidth3.symm ▸ hi
    exact (hRep3 i hi').symm.trans (hCols3 i hi')
  have hRaw := three_step_five_seven_four_last_carry_one q L ha hPrefix3
  obtain ⟨g, hg, hRep2⟩ :=
    iterPairs_representation n e q L 2 he (fun _ _ => rfl)
  obtain ⟨hWidth2, hCols2⟩ := canonical_columns_agree
    (orbit n 2) g p (iterPairs q L 2).1 W hg hp
  have hWhole2 : ∀ i, i < (iterPairs q L 2).1 →
      (iterPairs q L 2).2 i = columnSum p W i :=
    fun i hi => (hRep2 i hi).symm.trans (hCols2 i hi)
  have hCarryEq := FoldedDecimal.carry_congr_upto
    (iterPairs q L 2).2 (columnSum p W) (iterPairs q L 2).1 hWhole2
    (iterPairs q L 2).1 (Nat.le_refl _)
  simpa only [hWidth2] using hCarryEq.symm.trans hRaw

theorem actual196_five_seven_four_incoming_grows
    (T W Z : Nat) (p d : Nat → Nat)
    (hp : Canonical (orbit 196 (T - 1)) p W)
    (hd : Canonical (orbit 196 T) d Z)
    (hPrefix : Prefix (columnSum d Z) Z 5 7 4) :
    carry (columnSum p W) W = 1 ∧ 4 ≤ W ∧ Z = W + 1 ∧
    (∀ i, i < Z → nextColumns (columnSum p W) W i = columnSum d Z i) ∧
    3 ≤ T ∧ FiveSevenFourGrowingIncoming (columnSum p W) W := by
  have hAd := NormalizationBridge.canonical_admissible (orbit 196 T) d Z hd
  have hMinZ := prefix_width_ge_five (columnSum d Z) Z
    5 7 4 hAd hPrefix (by decide) (by decide)
  obtain ⟨e, M, he, _, hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds T
  have hSameWidth := (canonical_columns_agree (orbit 196 T) e d M Z he hd).1
  have hUpperZ : 2 * Z ≤ T + 7 := by
    simpa only [hSameWidth] using hUpper
  have hT : 3 ≤ T := age_from_width T Z hMinZ hUpperZ
  have hTime2 := LychrelCertificates.orbit_add 196 (T - 3) 2
  rw [time_two T hT] at hTime2
  have hTime3 := LychrelCertificates.orbit_add 196 (T - 3) 3
  rw [time_three T hT] at hTime3
  have hp' : Canonical (orbit (orbit 196 (T - 3)) 2) p W := by
    rw [← hTime2]
    exact hp
  have hd' : Canonical (orbit (orbit 196 (T - 3)) 3) d Z := by
    rw [← hTime3]
    exact hd
  have hCarry := numeric_three_step_five_seven_four_incoming_grows
    (orbit 196 (T - 3)) W Z p d (orbit_positive 196 (by decide) (T - 3))
    hp' hd' hPrefix
  have hStep : step (orbit 196 (T - 1)) = orbit 196 T := by
    change orbit 196 (T - 1 + 1) = orbit 196 T
    rw [time_one T hT]
  obtain ⟨f, hf, hRep⟩ := representation_next
    (orbit 196 (T - 1)) p (columnSum p W) W hp (fun _ _ => rfl)
  rw [hStep] at hf
  obtain ⟨hWidth, hColumns⟩ := canonical_columns_agree
    (orbit 196 T) f d (nextWidth (columnSum p W) W) Z hf hd
  have hZ : Z = W + 1 := hWidth.symm.trans
    (by simp only [nextWidth, hCarry, Nat.one_ne_zero, if_false])
  have hW : 4 ≤ W := predecessor_width W Z hZ hMinZ
  have hMap : ∀ i, i < Z →
      nextColumns (columnSum p W) W i = columnSum d Z i := by
    intro i hi
    have hi' : i < nextWidth (columnSum p W) W := hWidth.symm ▸ hi
    exact (hRep i hi').symm.trans (hColumns i hi')
  have hPhysical := five_seven_four_predecessor
    (columnSum p W) W
    (NormalizationBridge.canonical_admissible (orbit 196 (T - 1)) p W hp)
    (Nat.le_trans (by decide : 3 ≤ 4) hW)
    ((hMap 0 (active_three Z 0 hPrefix.1 (by decide))).trans hPrefix.2.1)
    ((hMap 1 (active_three Z 1 hPrefix.1 (by decide))).trans hPrefix.2.2.1)
    ((hMap 2 (active_three Z 2 hPrefix.1 (Nat.le_refl 2))).trans hPrefix.2.2.2)
  have hPorts : FiveSevenFourGrowingIncoming (columnSum p W) W := by
    rcases hPhysical.2 with hFlat | hGrow
    · exact False.elim (Nat.zero_ne_one (hFlat.1.symm.trans hCarry))
    · exact hGrow
  exact ⟨hCarry, hW, hZ, hMap, hT, hPorts⟩

#print axioms three_step_five_seven_four_last_carry_one
#print axioms numeric_three_step_five_seven_four_incoming_grows
#print axioms actual196_five_seven_four_incoming_grows

end P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
