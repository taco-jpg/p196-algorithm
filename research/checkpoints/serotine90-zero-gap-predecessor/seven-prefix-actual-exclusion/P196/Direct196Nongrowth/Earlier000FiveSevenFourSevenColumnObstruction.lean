import P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound
import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncoming
import P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The active seven-column cylinder [5,7,4,11,13,12,0] has no two-step
admissible incoming history. Growing incoming rows are excluded by
the three-column tail13,12,0. Nongrowing rows uniquely force
[2,13,11,15,6,6,0], whose incoming obstruction is imported.
All widths and carries concern the SAME rows. Symmetry gives target
width at least13, hence predecessor widths at least12 and11.
Any canonical actual196 row at age at least two avoids this cylinder.
This eliminates one prefix family, not every000 clock or P196.
-/
namespace P196.Direct196Nongrowth.Earlier000FiveSevenFourSevenColumnObstruction

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

def SevenPrefix (q : Nat → Nat) (L : Nat) : Prop :=
  7 ≤ L ∧ q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 4 ∧ q 3 = 11 ∧
    q 4 = 13 ∧ q 5 = 12 ∧ q 6 = 0

private theorem active_seven_index (L i : Nat) (hL : 7 ≤ L) (hi : i ≤ 6) :
    i < L := by omega

private theorem below_six_cases (i : Nat) (hi : i < 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

private theorem small_reflection_index (L : Nat)
    (hL : 7 ≤ L) (hSmall : ¬ 13 ≤ L) : L - 1 - 6 < 6 := by omega

private theorem seven_first_six_nonzero (q : Nat → Nat) (L i : Nat)
    (hp : SevenPrefix q L) (hi : i < 6) : q i ≠ 0 := by
  rcases below_six_cases i hi with h | h | h | h | h | h
  · simpa only [h, hp.2.1] using (by decide : (5 : Nat) ≠ 0)
  · simpa only [h, hp.2.2.1] using (by decide : (7 : Nat) ≠ 0)
  · simpa only [h, hp.2.2.2.1] using (by decide : (4 : Nat) ≠ 0)
  · simpa only [h, hp.2.2.2.2.1] using (by decide : (11 : Nat) ≠ 0)
  · simpa only [h, hp.2.2.2.2.2.1] using (by decide : (13 : Nat) ≠ 0)
  · simpa only [h, hp.2.2.2.2.2.2.1] using (by decide : (12 : Nat) ≠ 0)

theorem seven_prefix_width_ge_thirteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hp : SevenPrefix q L) : 13 ≤ L := by
  by_cases h : 13 ≤ L
  · exact h
  · have hi : 6 < L := active_seven_index L 6 hp.1 (Nat.le_refl 6)
    have hZero : q (L - 1 - 6) = 0 :=
      (ha.2.2.2.1 6 hi).symm.trans hp.2.2.2.2.2.2.2
    exact False.elim
      (seven_first_six_nonzero q L (L - 1 - 6) hp
        (small_reflection_index L hp.1 h) hZero)

private theorem seven_prefix_of_map
    (q s : Nat → Nat) (L W : Nat) (hW : L = W)
    (hMap : ∀ i, i < W → q i = s i) (hp : SevenPrefix s W) :
    SevenPrefix q L := by
  subst W
  refine ⟨hp.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hMap 0 (active_seven_index L 0 hp.1 (by decide))).trans hp.2.1
  · exact (hMap 1 (active_seven_index L 1 hp.1 (by decide))).trans hp.2.2.1
  · exact (hMap 2 (active_seven_index L 2 hp.1 (by decide))).trans hp.2.2.2.1
  · exact (hMap 3 (active_seven_index L 3 hp.1 (by decide))).trans hp.2.2.2.2.1
  · exact (hMap 4 (active_seven_index L 4 hp.1 (by decide))).trans hp.2.2.2.2.2.1
  · exact (hMap 5 (active_seven_index L 5 hp.1 (by decide))).trans hp.2.2.2.2.2.2.1
  · exact (hMap 6 (active_seven_index L 6 hp.1 (by decide))).trans hp.2.2.2.2.2.2.2

private theorem next_width_le_succ (q : Nat → Nat) (L : Nat) :
    nextWidth q L ≤ L + 1 := by
  unfold nextWidth
  split
  · exact Nat.le_add_right L 1
  · exact Nat.le_refl (L + 1)

private theorem width_before_thirteen (L W : Nat)
    (hNext : W ≤ L + 1) (hW : 13 ≤ W) : 12 ≤ L := by omega

private theorem width_before_twelve (L W : Nat)
    (hNext : W ≤ L + 1) (hW : 12 ≤ W) : 11 ≤ L := by omega

private theorem seven_of_twelve (L : Nat) (hL : 12 ≤ L) : 7 ≤ L := by omega

private theorem seven_of_eleven (L : Nat) (hL : 11 ≤ L) : 7 ≤ L := by omega

private theorem three_of_twelve (L : Nat) (hL : 12 ≤ L) : 3 ≤ L := by omega

private theorem two_age (T : Nat) (hT : 2 ≤ T) : T - 2 + 2 = T := by omega

private theorem back_index (L i : Nat) : L - 1 - i = L - (i + 1) := by omega

private theorem binary_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) :
    c = 1 := by omega

private theorem scalar_eleven_low_one (a b : Nat)
    (hb : b ≤ 1) (hH : 1 = (a + b) / 10)
    (hE : 11 = (a + 1) % 10 + (a + b) % 10) :
    a = 15 ∧ (a + 1) / 10 = 1 ∧ b = 0 := by omega

private theorem scalar_thirteen_low_one (a b : Nat)
    (hb : b ≤ 1) (hH : 0 = (a + b) / 10)
    (hE : 13 = (a + 1) % 10 + (a + b) % 10) :
    a = 6 ∧ (a + 1) / 10 = 0 ∧ b = 0 := by omega

private theorem seven_output_width_and_zero_carry
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : SevenPrefix (nextColumns q L) (nextWidth q L)) :
    12 ≤ L ∧ carry q L = 0 := by
  have hNext := NormalizationBridge.admissible_next q L ha
  have hWidth := seven_prefix_width_ge_thirteen
    (nextColumns q L) (nextWidth q L) hNext hp
  have hL : 12 ≤ L :=
    width_before_thirteen L (nextWidth q L) (next_width_le_succ q L) hWidth
  refine ⟨hL, ?_⟩
  by_cases hc : carry q L = 0
  · exact hc
  · have hcOne : carry q L = 1 := binary_nonzero _
      (carry_bounded q L ha.2.2.1 L (Nat.le_refl L)) hc
    have hi6 : 6 < L := active_seven_index L 6
      (seven_of_twelve L hL) (Nat.le_refl 6)
    have hIndex : 4 + 2 < L + 1 := Nat.lt_trans hi6 (Nat.lt_succ_self L)
    exact False.elim
      (P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound.growing_no_thirteen_twelve_zero
        q L 4 ha hcOne hIndex
        ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2⟩)

theorem seven_prefix_inverse
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : SevenPrefix (nextColumns q L) (nextWidth q L)) :
    12 ≤ L ∧
    (carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 11 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (L - 1) = 1 ∧ carry q (L - 2) = 1 ∧
      carry q (L - 3) = 1) ∧
    (q 3 = 15 ∧ q 4 = 6 ∧ q 5 = 6 ∧ q 6 = 0 ∧
      carry q 4 = 1 ∧ carry q 5 = 0 ∧ carry q 6 = 0 ∧ carry q 7 = 0 ∧
      carry q (L - 4) = 0 ∧ carry q (L - 5) = 0 ∧
      carry q (L - 6) = 0 ∧ carry q (L - 7) = 0) := by
  obtain ⟨hL, hc⟩ := seven_output_width_and_zero_carry q L ha hp
  have hL7 := seven_of_twelve L hL
  have hFirst := P196.Direct196Nongrowth.Earlier000FiveSevenFourIncoming.five_seven_four_predecessor
    q L ha (three_of_twelve L hL) hp.2.1 hp.2.2.1 hp.2.2.2.1
  have hFlat :
      carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 11 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (L - 1) = 1 ∧ carry q (L - 2) = 1 ∧ carry q (L - 3) = 1 := by
    rcases hFirst.2 with hFlat | hGrow
    · exact hFlat
    · have hFalse : (0 : Nat) ≠ 1 := by decide
      exact False.elim (hFalse (hc.symm.trans hGrow.1))
  have hLow3 : carry q 3 = 1 := hFlat.2.2.2.2.2.2.2.1
  have hBack3 : carry q (L - 3) = 1 := hFlat.2.2.2.2.2.2.2.2.2.2
  have hActive3 : 3 < L := active_seven_index L 3 hL7 (by decide)
  have hBound4 := carry_bounded q L ha.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hHigh3 : 1 = (q 3 + carry q (L - 4)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack3] using
      (folded_carry_transition q L 3 hActive3 ha.2.2.2.1).2
  have hEmission3 :
      11 = (q 3 + 1) % 10 + (q 3 + carry q (L - 4)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, hp.2.2.2.2.1, hLow3] using
      folded_emission_no_overflow q L 3 hActive3 ha.2.2.2.1 hc
  have hInv3 := scalar_eleven_low_one
    (q 3) (carry q (L - 4)) hBound4 hHigh3 hEmission3
  have hLow4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    simpa only [hLow3] using hInv3.2.1
  have hBack4 : carry q (L - 4) = 0 := hInv3.2.2
  have hActive4 : 4 < L := active_seven_index L 4 hL7 (by decide)
  have hBound5 := carry_bounded q L ha.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hHigh4 : 0 = (q 4 + carry q (L - 5)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack4] using
      (folded_carry_transition q L 4 hActive4 ha.2.2.2.1).2
  have hEmission4 :
      13 = (q 4 + 1) % 10 + (q 4 + carry q (L - 5)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, hp.2.2.2.2.2.1, hLow4] using
      folded_emission_no_overflow q L 4 hActive4 ha.2.2.2.1 hc
  have hInv4 := scalar_thirteen_low_one
    (q 4) (carry q (L - 5)) hBound5 hHigh4 hEmission4
  have hLow5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    simpa only [hLow4] using hInv4.2.1
  have hBack5 : carry q (L - 5) = 0 := hInv4.2.2
  have hInv5 := even_no_overflow_inverse q L 5 6 ha
    (active_seven_index L 5 hL7 (by decide)) hc hLow5 hBack5 hp.2.2.2.2.2.2.1
  have hLow6 : carry q 6 = 0 := hInv5.2.1
  have hBack6 : carry q (L - 6) = 0 := by
    simpa only [back_index, Nat.reduceAdd] using hInv5.2.2
  have hInv6 := even_no_overflow_inverse q L 6 0 ha
    (active_seven_index L 6 hL7 (by decide)) hc hLow6 hBack6 hp.2.2.2.2.2.2.2
  have hLow7 : carry q 7 = 0 := hInv6.2.1
  have hBack7 : carry q (L - 7) = 0 := by
    simpa only [back_index, Nat.reduceAdd] using hInv6.2.2
  exact ⟨hL, hFlat,
    ⟨hInv3.1, hInv4.1, hInv5.1, hInv6.1, hLow4, hLow5, hLow6, hLow7,
      hBack4, hBack5, hBack6, hBack7⟩⟩

theorem no_two_step_seven_prefix
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ¬ SevenPrefix (iterPairs q L 2).2 (iterPairs q L 2).1 := by
  intro hp
  have hNext := NormalizationBridge.admissible_next q L ha
  have hInv := seven_prefix_inverse (nextColumns q L) (nextWidth q L) hNext hp
  have hL : 11 ≤ L := width_before_twelve L (nextWidth q L)
    (next_width_le_succ q L) hInv.1
  rcases hInv.2.1 with ⟨_, _, h0, h1, h2, _, _, _, _, _, _⟩
  rcases hInv.2.2 with ⟨h3, h4, h5, h6, _, _, _, _, _, _, _, _⟩
  exact P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction.no_output_prefix_two_thirteen_eleven_fifteen_six_six_zero
    q L ha (seven_of_eleven L hL) h0 h1 h2 h3 h4 h5 h6

theorem numeric_two_step_no_seven_prefix
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 2) d L) :
    ¬ SevenPrefix (columnSum d L) L := by
  obtain ⟨e, W, he⟩ := canonical_exists n hn
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f, hf, hRep⟩ :=
    iterPairs_representation n e q W 2 he (fun _ _ => rfl)
  obtain ⟨hWidth, hColumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit n 2) f d (iterPairs q W 2).1 L hf hd
  intro hp
  apply no_two_step_seven_prefix q W ha
  apply seven_prefix_of_map (iterPairs q W 2).2 (columnSum d L)
    (iterPairs q W 2).1 L hWidth ?_ hp
  intro i hi
  have hi' : i < (iterPairs q W 2).1 := hWidth.symm ▸ hi
  exact (hRep i hi').symm.trans (hColumns i hi')

theorem actual196_after_two_no_seven_prefix
    (T : Nat) (hT : 2 ≤ T) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 T) d L) :
    ¬ SevenPrefix (columnSum d L) L := by
  have hTime := LychrelCertificates.orbit_add 196 (T - 2) 2
  rw [two_age T hT] at hTime
  have hCanonical : Canonical (orbit (orbit 196 (T - 2)) 2) d L := by
    rw [← hTime]
    exact hd
  exact numeric_two_step_no_seven_prefix (orbit 196 (T - 2))
    (orbit_positive 196 (by decide) (T - 2)) d L hCanonical

#print axioms seven_prefix_width_ge_thirteen
#print axioms seven_prefix_inverse
#print axioms no_two_step_seven_prefix
#print axioms numeric_two_step_no_seven_prefix
#print axioms actual196_after_two_no_seven_prefix

end P196.Direct196Nongrowth.Earlier000FiveSevenFourSevenColumnObstruction
