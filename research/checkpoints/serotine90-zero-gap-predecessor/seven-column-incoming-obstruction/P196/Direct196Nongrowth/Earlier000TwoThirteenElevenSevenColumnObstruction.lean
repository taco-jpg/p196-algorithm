import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The exact physical seven-column word [2,13,11,15,6,6,0] has no
admissible predecessor of width at least seven. The ordinary carries
and reflected carries below are ports of the SAME row q.
This excludes one fixed incoming cylinder, not every local000 history.
-/
namespace P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem active_index (L i : Nat) (hL : 7 ≤ L) (hi : i ≤ 6) :
    i < L := by omega

private theorem two_le_width (L : Nat) (hL : 7 ≤ L) : 2 ≤ L := by omega

private theorem back_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by omega

private theorem binary_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) :
    c = 1 := by omega

private theorem scalar_thirteen (a b : Nat)
    (hb : b ≤ 1) (hH : 0 = (a + b) / 10)
    (hE : 13 = a % 10 + (a + b) % 10) :
    a = 6 ∧ a / 10 = 0 ∧ b = 1 := by omega

private theorem scalar_eleven (a b : Nat)
    (hb : b ≤ 1) (hH : 1 = (a + b) / 10)
    (hE : 11 = a % 10 + (a + b) % 10) :
    a = 15 ∧ a / 10 = 1 ∧ b = 1 := by omega

private theorem scalar_fifteen (a b : Nat)
    (hb : b ≤ 1) (hH : 1 = (a + b) / 10)
    (hE : 15 = (a + 1) % 10 + (a + b) % 10) :
    a = 17 ∧ (a + 1) / 10 = 1 ∧ b = 0 := by omega

private theorem scalar_six_low_one (a b : Nat)
    (hb : b ≤ 1) (hH : 0 = (a + b) / 10)
    (hE : 6 = (a + 1) % 10 + (a + b) % 10) :
    a = 2 ∧ (a + 1) / 10 = 0 ∧ b = 1 := by omega

private theorem scalar_six_high_one (a b : Nat)
    (hb : b ≤ 1) (hH : 1 = (a + b) / 10)
    (hE : 6 = a % 10 + (a + b) % 10) :
    a = 13 ∧ a / 10 = 1 ∧ b = 0 := by omega

private theorem scalar_zero_impossible (a b : Nat)
    (hb : b ≤ 1) (hH : 0 = (a + b) / 10)
    (hE : 0 = (a + 1) % 10 + (a + b) % 10) : False := by omega

theorem no_output_prefix_two_thirteen_eleven_fifteen_six_six_zero
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 7 ≤ L)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 11)
    (h3 : nextColumns q L 3 = 15)
    (h4 : nextColumns q L 4 = 6)
    (h5 : nextColumns q L 5 = 6)
    (h6 : nextColumns q L 6 = 0) : False := by
  have hcBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · have hcOne : carry q L = 1 := binary_nonzero _ hcBound hz
      have hUpper := overflow_outer_two_second_le_eleven
        q L ha (two_le_width L hL) hcOne h0
      have hFalse : ¬ (13 ≤ 11) := by decide
      exact False.elim (hFalse (by simpa only [h1] using hUpper))
  have hHead := even_no_overflow_inverse q L 0 1 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) h0
  have hLow1 : carry q 1 = 0 := hHead.2.1
  have hBack1 : carry q (L - 1) = 0 := by
    simpa only [Nat.sub_zero] using hHead.2.2
  have hActive1 : 1 < L := active_index L 1 hL (by decide)
  have hBound2 := carry_bounded q L ha.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hHigh1 : 0 = (q 1 + carry q (L - 2)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack1] using
      (folded_carry_transition q L 1 hActive1 ha.2.2.2.1).2
  have hEmission1 :
      13 = q 1 % 10 + (q 1 + carry q (L - 2)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, h1, hLow1, Nat.add_zero] using
      folded_emission_no_overflow q L 1 hActive1 ha.2.2.2.1 hc
  have hInv1 := scalar_thirteen
    (q 1) (carry q (L - 2)) hBound2 hHigh1 hEmission1
  have hLow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    simpa only [hLow1, Nat.add_zero] using hInv1.2.1
  have hBack2 : carry q (L - 2) = 1 := hInv1.2.2
  have hActive2 : 2 < L := active_index L 2 hL (by decide)
  have hBound3 := carry_bounded q L ha.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hHigh2 : 1 = (q 2 + carry q (L - 3)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack2] using
      (folded_carry_transition q L 2 hActive2 ha.2.2.2.1).2
  have hEmission2 :
      11 = q 2 % 10 + (q 2 + carry q (L - 3)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, h2, hLow2, Nat.add_zero] using
      folded_emission_no_overflow q L 2 hActive2 ha.2.2.2.1 hc
  have hInv2 := scalar_eleven
    (q 2) (carry q (L - 3)) hBound3 hHigh2 hEmission2
  have hLow3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    simpa only [hLow2, Nat.add_zero] using hInv2.2.1
  have hBack3 : carry q (L - 3) = 1 := hInv2.2.2
  have hActive3 : 3 < L := active_index L 3 hL (by decide)
  have hBound4 := carry_bounded q L ha.2.2.1 (L - 4) (Nat.sub_le L 4)
  have hHigh3 : 1 = (q 3 + carry q (L - 4)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack3] using
      (folded_carry_transition q L 3 hActive3 ha.2.2.2.1).2
  have hEmission3 :
      15 = (q 3 + 1) % 10 + (q 3 + carry q (L - 4)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, h3, hLow3, Nat.add_zero] using
      folded_emission_no_overflow q L 3 hActive3 ha.2.2.2.1 hc
  have hInv3 := scalar_fifteen
    (q 3) (carry q (L - 4)) hBound4 hHigh3 hEmission3
  have hLow4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    simpa only [hLow3, Nat.add_zero] using hInv3.2.1
  have hBack4 : carry q (L - 4) = 0 := hInv3.2.2
  have hActive4 : 4 < L := active_index L 4 hL (by decide)
  have hBound5 := carry_bounded q L ha.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hHigh4 : 0 = (q 4 + carry q (L - 5)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack4] using
      (folded_carry_transition q L 4 hActive4 ha.2.2.2.1).2
  have hEmission4 :
      6 = (q 4 + 1) % 10 + (q 4 + carry q (L - 5)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, h4, hLow4, Nat.add_zero] using
      folded_emission_no_overflow q L 4 hActive4 ha.2.2.2.1 hc
  have hInv4 := scalar_six_low_one
    (q 4) (carry q (L - 5)) hBound5 hHigh4 hEmission4
  have hLow5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    simpa only [hLow4, Nat.add_zero] using hInv4.2.1
  have hBack5 : carry q (L - 5) = 1 := hInv4.2.2
  have hActive5 : 5 < L := active_index L 5 hL (by decide)
  have hBound6 := carry_bounded q L ha.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hHigh5 : 1 = (q 5 + carry q (L - 6)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack5] using
      (folded_carry_transition q L 5 hActive5 ha.2.2.2.1).2
  have hEmission5 :
      6 = q 5 % 10 + (q 5 + carry q (L - 6)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, h5, hLow5, Nat.add_zero] using
      folded_emission_no_overflow q L 5 hActive5 ha.2.2.2.1 hc
  have hInv5 := scalar_six_high_one
    (q 5) (carry q (L - 6)) hBound6 hHigh5 hEmission5
  have hLow6 : carry q 6 = 1 := by
    change (q 5 + carry q 5) / 10 = 1
    simpa only [hLow5, Nat.add_zero] using hInv5.2.1
  have hBack6 : carry q (L - 6) = 0 := hInv5.2.2
  have hActive6 : 6 < L := active_index L 6 hL (by decide)
  have hBound7 := carry_bounded q L ha.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hHigh6 : 0 = (q 6 + carry q (L - 7)) / 10 := by
    simpa only [back_index, Nat.reduceAdd, hBack6] using
      (folded_carry_transition q L 6 hActive6 ha.2.2.2.1).2
  have hEmission6 :
      0 = (q 6 + 1) % 10 + (q 6 + carry q (L - 7)) % 10 := by
    simpa only [back_index, Nat.reduceAdd, h6, hLow6, Nat.add_zero] using
      folded_emission_no_overflow q L 6 hActive6 ha.2.2.2.1 hc
  exact scalar_zero_impossible
    (q 6) (carry q (L - 7)) hBound7 hHigh6 hEmission6

#print axioms no_output_prefix_two_thirteen_eleven_fifteen_six_six_zero

end P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction
