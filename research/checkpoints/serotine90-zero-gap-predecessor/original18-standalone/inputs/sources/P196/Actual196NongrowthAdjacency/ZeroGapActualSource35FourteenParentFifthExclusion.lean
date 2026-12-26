import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible
import P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile
import P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile

/-!
SOURCE_ONLY_NATIVE_PENDING.
The existing actual incoming classifiers are reused without proof changes.
The first endpoint has the original four-coefficient caller and excludes only
its fifth coefficient14. Its age is derived from the accepted width bound.
The second endpoint removes the actual fourth14 branch only under the
explicit SAME forward fifth9-or10 context. It neither assumes nor proves a
global first-palindrome selector. All earlier global source bodies stay fixed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible
open P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem actual_column_bounds
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
      (q i + carry q (L-1-i)) / 10 = carry q (L-i) := by
  refine ⟨hq.2.2.1 i hi, ?_, ?_⟩
  · exact carry_bounded q L hq.2.2.1 (L-1-i) (by omega)
  · exact (folded_carry_transition q L i hi hq.2.2.2.1).2.symm
private theorem actual_nongrowing_cell
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L)
    (hNG : carry q L = 0) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
    (q i + carry q (L-1-i)) / 10 = carry q (L-i) ∧
    (q i + carry q i) % 10 + (q i + carry q (L-1-i)) % 10 =
      nextColumns q L i := by
  obtain ⟨hb, hh, ht⟩ := actual_column_bounds q L i hq hi
  exact ⟨hb, hh, ht, (folded_emission_no_overflow q L i hi
    hq.2.2.2.1 hNG).symm⟩
private theorem canonical_step_pair_predecessor
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) :
    ∃ a V, Canonical n a V ∧
      Admissible V (columnSum a V) ∧
      nextWidth (columnSum a V) V = L ∧
      (∀ i, i < L → columnSum d L i =
        nextColumns (columnSum a V) V i) := by
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  have hv : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a (columnSum a V) V ha (fun _ _ => rfl)
  have hW : nextWidth (columnSum a V) V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth (columnSum a V) V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hd he).mp rfl
  have hjoin : ∀ i, i < L → columnSum d L i =
      nextColumns (columnSum a V) V i := by
    intro i hi
    exact (hsame i hi).trans (hrep i hi)
  exact ⟨a, V, ha, hv, hW, hjoin⟩


theorem actual196_five_two_seven_fourteen_fifth_ne_fourteen
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 5 ≤ L)
    (h0 : columnSum d L 0 = 5)
    (h1 : columnSum d L 1 = 2)
    (h2 : columnSum d L 2 = 7)
    (h3 : columnSum d L 3 = 14) :
    columnSum d L 4 ≠ 14 := by
  intro h4
  obtain ⟨e, J, he, _hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hJL : J = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e J he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) d L hd)
  have hk3 : 3 ≤ k := by omega
  obtain ⟨p, z, h, hpCan, hpAdm, hpNG, _hpWidth, hpd, _hh,
    hpWord, hpLow, hpHigh, hpCases⟩ :=
    actual196_five_two_seven_incoming_profile k L 14 d
      (by omega) hd hL (Or.inr (Or.inr rfl)) h0 h1 h2 h3
  have hzh : z = 7 ∧ h = 0 := by
    rcases hpCases with ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hz, hh⟩
    · omega
    · omega
    · exact ⟨hz, hh⟩
  have hp0 : columnSum p L 0 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hpWord
  have hp1 : columnSum p L 1 = 11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hpWord
  have hp2 : columnSum p L 2 = 3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hpWord
  have hp3 : columnSum p L 3 = 7 := by
    have hz : columnSum p L 3 = z :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hpWord
    omega
  have hpl4 : carry (columnSum p L) 4 = 0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hpLow
  have hpr4 : carry (columnSum p L) (L-4) = 0 := by
    have hc : carry (columnSum p L) (L-4) = h :=
      congrArg (fun xs : List Nat => xs.getD 4 0) hpHigh
    omega
  obtain ⟨hbp4, hhr5, htr4, hep4⟩ :=
    actual_nongrowing_cell (columnSum p L) L 4 hpAdm (by omega) hpNG
  have hi4 : L-1-4 = L-5 := by omega
  simp only [hi4] at hhr5 htr4 hep4
  rw [hpr4] at htr4
  rw [hpl4, Nat.add_zero, hpd 4 (by omega), h4] at hep4
  have hp4 : columnSum p L 4 = 7 := by omega
  have hs2 : step (orbit 196 (k-2)) = orbit 196 (k-1) := by
    have ht := (LychrelCertificates.orbit_add 196 (k-2) 1).symm
    have hi : k-2+1 = k-1 := by omega
    simpa only [hi] using ht
  have hpStep : Canonical (step (orbit 196 (k-2))) p L := by
    rw [hs2]
    exact hpCan
  obtain ⟨x, X, hxCan, hxAdm, hxP, hpx⟩ :=
    canonical_step_pair_predecessor (orbit 196 (k-2)) p L
      (DecimalDigits.orbit_positive 196 (by decide) (k-2)) hpStep
  have hs3 : step (orbit 196 (k-3)) = orbit 196 (k-2) := by
    have ht := (LychrelCertificates.orbit_add 196 (k-3) 1).symm
    have hi : k-3+1 = k-2 := by omega
    simpa only [hi] using ht
  have hxStep : Canonical (step (orbit 196 (k-3))) x X := by
    rw [hs3]
    exact hxCan
  obtain ⟨v, V, _hvCan, hvAdm, hvX, hxv⟩ :=
    canonical_step_pair_predecessor (orbit 196 (k-3)) x X
      (DecimalDigits.orbit_positive 196 (by decide) (k-3)) hxStep
  have hnextW : 5 ≤ nextWidth (columnSum x X) X := by
    rw [hxP]
    exact hL
  exact two_incoming_two_eleven_three_seven_seven_impossible
    (columnSum v V) (columnSum x X) V X hvAdm hxAdm hvX
    (fun i hi => (hxv i hi).symm) hnextW
    ((hpx 0 (by omega)).symm.trans hp0)
    ((hpx 1 (by omega)).symm.trans hp1)
    ((hpx 2 (by omega)).symm.trans hp2)
    ((hpx 3 (by omega)).symm.trans hp3)
    ((hpx 4 (by omega)).symm.trans hp4)

theorem actual196_ten_four_fifteen_nine_small_fifth_incoming_nine
    (k : Nat) (r : Nat → Nat) (W : Nat)
    (hr : Canonical (orbit 196 k) r W) (hW : 5 ≤ W)
    (h0 : columnSum r W 0 = 10)
    (h1 : columnSum r W 1 = 4)
    (h2 : columnSum r W 2 = 15)
    (h3 : columnSum r W 3 = 9)
    (h4 : columnSum r W 4 = 9 ∨ columnSum r W 4 = 10) :
    ∃ d : Nat → Nat,
      Canonical (orbit 196 (k-1)) d W ∧
      Admissible W (columnSum d W) ∧
      carry (columnSum d W) W = 0 ∧
      nextWidth (columnSum d W) W = W ∧
      (∀ i, i < W → nextColumns (columnSum d W) W i = columnSum r W i) ∧
      [columnSum d W 0, columnSum d W 1,
        columnSum d W 2, columnSum d W 3] = [5,2,7,9] ∧
      [carry (columnSum d W) 0, carry (columnSum d W) 1,
        carry (columnSum d W) 2, carry (columnSum d W) 3,
        carry (columnSum d W) 4] = [0,0,0,0,0] ∧
      [carry (columnSum d W) W, carry (columnSum d W) (W-1),
        carry (columnSum d W) (W-2), carry (columnSum d W) (W-3),
        carry (columnSum d W) (W-4)] = [0,0,0,1,1] := by
  obtain ⟨e, J, he, _hlower, hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hJW : J = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e J he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) r W hr)
  have hk : 0 < k := by omega
  obtain ⟨d, L, hd, hdAdm, _hL4, hdWidth, hdr, hcases⟩ :=
    actual196_ten_four_surviving_parent_incoming_profile
      k W 1 1 r hk hr hW (by decide) (by decide) (by decide)
      h0 h1 (by simpa using h2) (by simpa using h3)
  rcases hcases with hG | hNG
  · have hbad : (1 : Nat) = 0 := hG.1
    omega
  · obtain ⟨hdNG, hLW, hdHead, hoptions⟩ := hNG
    rw [hLW] at hd hdAdm hdNG hdHead hoptions hdWidth hdr
    rcases hoptions with hzero | hten | hlast
    · have hbad : (1 : Nat) = 0 := hzero.1
      omega
    · have hbad : (1 : Nat) = 0 := hten.2.1
      omega
    · obtain ⟨_hv, _hw, b, hb, hd2, hd3, hdLow, hdHigh⟩ := hlast
      have hd0 : columnSum d W 0 = 5 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) hdHead
      have hd1 : columnSum d W 1 = 2 :=
        congrArg (fun xs : List Nat => xs.getD 1 0) hdHead
      have hdl4 : carry (columnSum d W) 4 = b :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hdLow
      have hdr4 : carry (columnSum d W) (W-4) = 1 :=
        congrArg (fun xs : List Nat => xs.getD 4 0) hdHigh
      have hb0 : b = 0 := by
        by_cases hz : b = 0
        · exact hz
        · have hb1 : b = 1 := by omega
          have hd3fourteen : columnSum d W 3 = 14 := by omega
          obtain ⟨hbd4, hhr5, htr4, hed4⟩ :=
            actual_nongrowing_cell (columnSum d W) W 4 hdAdm (by omega) hdNG
          have hi4 : W-1-4 = W-5 := by omega
          simp only [hi4] at hhr5 htr4 hed4
          rw [hdr4] at htr4
          rw [hdl4, hb1, hdr 4 (by omega)] at hed4
          have hd4 : columnSum d W 4 = 14 := by
            rcases h4 with h9 | h10
            · rw [h9] at hed4
              omega
            · rw [h10] at hed4
              omega
          exact False.elim
            ((actual196_five_two_seven_fourteen_fifth_ne_fourteen
              (k-1) d W hd hW hd0 hd1 hd2 hd3fourteen) hd4)
      have hd3nine : columnSum d W 3 = 9 := by omega
      refine ⟨d, hd, hdAdm, hdNG, hdWidth, hdr, ?_, ?_, hdHigh⟩
      · simp only [hd0, hd1, hd2, hd3nine]
      · simpa only [hb0] using hdLow

#print axioms actual196_five_two_seven_fourteen_fifth_ne_fourteen
#print axioms actual196_ten_four_fifteen_nine_small_fifth_incoming_nine

end P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion
