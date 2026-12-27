import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingSevenProfile
import P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible

/-!
SOURCE_ONLY_UNCOMPILED.
The original18 caller and all231 prior selected terms remain literal.
Four actual canonical predecessors at t-26,t-27,t-28,t-29 are retained
with every finite join and derived widths21,20,19,18. They supply the
full29 four-edge obstruction on the SAME older s at t-25.
Thus the first bit sa of the growing seven-cell profile is zero.
No different original bit, arbitrary local occurrence, caller age or
new forward premise is substituted. The two private canonical proofs
are literal from preparationac076; the N2 selection is bound separately.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingFirstBitZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open ZeroGapGrowingNineCorridorFirstDeparture
open ZeroGapGrowingNineMirrorTailForcesHighCut
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapFiveSixSelectedFourthIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapTwoThirteenSelectedFourthIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveNineEightIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixFourFourteenIncoming
open P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound

open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveFourNineFourIncoming

open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem canonical_four_older_rows
    (t S : Nat) (s : Nat → Nat)
    (hLate : 110 ≤ t) (hS : 22 ≤ S)
    (hs : Canonical (orbit 196 (t-25)) s S) :
    ∃ (s1 : Nat → Nat) (S1 : Nat) (s2 : Nat → Nat) (S2 : Nat)
      (s3 : Nat → Nat) (S3 : Nat) (s4 : Nat → Nat) (S4 : Nat),
      Canonical (orbit 196 (t-26)) s1 S1 ∧
      Admissible S1 (columnSum s1 S1) ∧
      nextWidth (columnSum s1 S1) S1 = S ∧
      (∀ j, j < S → nextColumns (columnSum s1 S1) S1 j = columnSum s S j) ∧
      21 ≤ S1 ∧
      Canonical (orbit 196 (t-27)) s2 S2 ∧
      Admissible S2 (columnSum s2 S2) ∧
      nextWidth (columnSum s2 S2) S2 = S1 ∧
      (∀ j, j < S1 → nextColumns (columnSum s2 S2) S2 j = columnSum s1 S1 j) ∧
      20 ≤ S2 ∧
      Canonical (orbit 196 (t-28)) s3 S3 ∧
      Admissible S3 (columnSum s3 S3) ∧
      nextWidth (columnSum s3 S3) S3 = S2 ∧
      (∀ j, j < S2 → nextColumns (columnSum s3 S3) S3 j = columnSum s2 S2 j) ∧
      19 ≤ S3 ∧
      Canonical (orbit 196 (t-29)) s4 S4 ∧
      Admissible S4 (columnSum s4 S4) ∧
      nextWidth (columnSum s4 S4) S4 = S3 ∧
      (∀ j, j < S3 → nextColumns (columnSum s4 S4) S4 j = columnSum s3 S3 j) ∧
      18 ≤ S4 := by
  have hTime1 : (t-26)+1 = t-25 := by omega
  have hStep1 : step (orbit 196 (t-26)) = orbit 196 (t-25) := by
    have h := (LychrelCertificates.orbit_add 196 (t-26) 1).symm
    simpa only [hTime1] using h
  have hNext1 : Canonical (step (orbit 196 (t-26))) s S := by
    rw [hStep1]
    exact hs
  obtain ⟨s1,S1,hs1Can,hs1Adm,hs1Width,hs1Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-26)) s S
      (DecimalDigits.orbit_positive 196 (by decide) (t-26)) hNext1
  have hs1Join : ∀ j, j < S →
      nextColumns (columnSum s1 S1) S1 j = columnSum s S j := by
    intro j hj
    exact (hs1Back j hj).symm
  have hS1Large : 21 ≤ S1 := by
    have hWidth := hs1Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hTime2 : (t-27)+1 = t-26 := by omega
  have hStep2 : step (orbit 196 (t-27)) = orbit 196 (t-26) := by
    have h := (LychrelCertificates.orbit_add 196 (t-27) 1).symm
    simpa only [hTime2] using h
  have hNext2 : Canonical (step (orbit 196 (t-27))) s1 S1 := by
    rw [hStep2]
    exact hs1Can
  obtain ⟨s2,S2,hs2Can,hs2Adm,hs2Width,hs2Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-27)) s1 S1
      (DecimalDigits.orbit_positive 196 (by decide) (t-27)) hNext2
  have hs2Join : ∀ j, j < S1 →
      nextColumns (columnSum s2 S2) S2 j = columnSum s1 S1 j := by
    intro j hj
    exact (hs2Back j hj).symm
  have hS2Large : 20 ≤ S2 := by
    have hWidth := hs2Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hTime3 : (t-28)+1 = t-27 := by omega
  have hStep3 : step (orbit 196 (t-28)) = orbit 196 (t-27) := by
    have h := (LychrelCertificates.orbit_add 196 (t-28) 1).symm
    simpa only [hTime3] using h
  have hNext3 : Canonical (step (orbit 196 (t-28))) s2 S2 := by
    rw [hStep3]
    exact hs2Can
  obtain ⟨s3,S3,hs3Can,hs3Adm,hs3Width,hs3Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-28)) s2 S2
      (DecimalDigits.orbit_positive 196 (by decide) (t-28)) hNext3
  have hs3Join : ∀ j, j < S2 →
      nextColumns (columnSum s3 S3) S3 j = columnSum s2 S2 j := by
    intro j hj
    exact (hs3Back j hj).symm
  have hS3Large : 19 ≤ S3 := by
    have hWidth := hs3Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hTime4 : (t-29)+1 = t-28 := by omega
  have hStep4 : step (orbit 196 (t-29)) = orbit 196 (t-28) := by
    have h := (LychrelCertificates.orbit_add 196 (t-29) 1).symm
    simpa only [hTime4] using h
  have hNext4 : Canonical (step (orbit 196 (t-29))) s3 S3 := by
    rw [hStep4]
    exact hs3Can
  obtain ⟨s4,S4,hs4Can,hs4Adm,hs4Width,hs4Back⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-29)) s3 S3
      (DecimalDigits.orbit_positive 196 (by decide) (t-29)) hNext4
  have hs4Join : ∀ j, j < S3 →
      nextColumns (columnSum s4 S4) S4 j = columnSum s3 S3 j := by
    intro j hj
    exact (hs4Back j hj).symm
  have hS4Large : 18 ≤ S4 := by
    have hWidth := hs4Width
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  exact ⟨s1,S1,s2,S2,s3,S3,s4,S4,hs1Can,hs1Adm,hs1Width,hs1Join,hS1Large,hs2Can,hs2Adm,hs2Width,hs2Join,hS2Large,hs3Can,hs3Adm,hs3Width,hs3Join,hS3Large,hs4Can,hs4Adm,hs4Width,hs4Join,hS4Large⟩

theorem original88_retained_oldest_growing_first_bit_zero
    (t K e13 f13 u17c v17c w17c H17c : Nat)
    (x13 p14c q15c r16c a17c : Nat → Nat)
    (hK : 28 ≤ K)
    (hRows : DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c)
    (he : e13 ≤ 1)
    (hPrefix : wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13])
    (hwOne : w17c = 1) :
    (DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c ∧ columnSum p14c ((K-1)-1) 4 = 1 + 4 * e13 ∧ carry ( columnSum p14c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum p14c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = e13 ∧ columnSum q15c ((K-1)-1) 4 = 2 * e13 ∧ carry ( columnSum q15c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum q15c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum r16c ((K-1)-1) 4 = e13 ∧ carry ( columnSum r16c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum r16c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum a17c ( ((K-1)-1) - 1 ) 4 = 9 + e13 ∧ carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) 5 = 1 ∧ ( e13 = 0 → carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) ( ( ((K-1)-1) - 1 ) - 5 ) = 1 ) ∧
    (u17c = 0 →
      ∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1) ∧
    (u17c = 0 →
      ∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 ∧
        (f13 ≤ 1 ∧
         columnSum r16c ((K-1)-1) 5 = 1 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) = f13 ∧
         columnSum q15c ((K-1)-1) 5 = 2 + 2*f13 ∧
         columnSum p14c ((K-1)-1) 5 = 4 + 4*f13 ∧
         columnSum a17c (((K-1)-1)-1) 5 = 10 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum q15c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum p14c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum a17c (((K-1)-1)-1)) 6 = 1 ∧
         columnSum d (((K-1)-1)-1) 5 = 15 ∧
         carry (columnSum d (((K-1)-1)-1)) 6 = 1 ∧
         carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = f13 ∧
         (∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 ((t-18)-1)) p (((K-1)-1)-1) ∧
      Admissible (((K-1)-1)-1) (columnSum p (((K-1)-1)-1)) ∧
      12 ≤ (((K-1)-1)-1) ∧ 18 ≤ (t-18) ∧
      carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
      nextWidth (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum d (((K-1)-1)-1) i) ∧
      [columnSum p (((K-1)-1)-1) 0, columnSum p (((K-1)-1)-1) 1, columnSum p (((K-1)-1)-1) 2, columnSum p (((K-1)-1)-1) 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p (((K-1)-1)-1)) 0, carry (columnSum p (((K-1)-1)-1)) 1,
        carry (columnSum p (((K-1)-1)-1)) 2, carry (columnSum p (((K-1)-1)-1)) 3, carry (columnSum p (((K-1)-1)-1)) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p (((K-1)-1)-1) 4 = 9+e ∧
      carry (columnSum p (((K-1)-1)-1)) 5 = e ∧
      carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9) ∨
       (e = 1 ∧ columnSum d (((K-1)-1)-1) 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ (((K-1)-1)-1) ∧ 9 ≤ ((t-18)-1) ∧
      Canonical (orbit 196 ((t-18)-2)) q (((K-1)-1)-1) ∧
      Canonical (orbit 196 ((t-18)-3)) v V ∧
      Admissible (((K-1)-1)-1) (columnSum q (((K-1)-1)-1)) ∧ Admissible V (columnSum v V) ∧
      V+1 = (((K-1)-1)-1) ∧
      nextWidth (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      nextWidth (columnSum v V) V = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum p (((K-1)-1)-1) i) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum v V) V i = columnSum q (((K-1)-1)-1) i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q (((K-1)-1)-1)) V (((K-1)-1)-1) ∧
      [columnSum q (((K-1)-1)-1) 0, columnSum q (((K-1)-1)-1) 1, columnSum q (((K-1)-1)-1) 2, columnSum q (((K-1)-1)-1) 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q (((K-1)-1)-1)) 0, carry (columnSum q (((K-1)-1)-1)) 1, carry (columnSum q (((K-1)-1)-1)) 2,
        carry (columnSum q (((K-1)-1)-1)) 3, carry (columnSum q (((K-1)-1)-1)) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-2),
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-3), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ (((K-1)-1)-1) ∧ 11 ≤ ((t-18)-1) ∧
      columnSum q (((K-1)-1)-1) 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q (((K-1)-1)-1)) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = e ∧
        columnSum p (((K-1)-1)-1) 4 = 9+e ∧ carry (columnSum p (((K-1)-1)-1)) 5 = e) ∧
      12 ≤ (((K-1)-1)-1) ∧ 17 ≤ ((t-18)-1) ∧
      carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 0 ∧
      columnSum p (((K-1)-1)-1) 4 = 9 ∧ carry (columnSum p (((K-1)-1)-1)) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q (((K-1)-1)-1)) (columnSum p (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q (((K-1)-1)-1))
            (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q (((K-1)-1)-1))
          (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        i+4 < V ∧ 2*i < V ∧
        i = 5 ∧ columnSum v V 5 = 18 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        carry (columnSum q (((K-1)-1)-1)) 6 = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) 6 = 1 ∧
        8 ≤ columnSum q (((K-1)-1)-1) 6 ∧
        columnSum q (((K-1)-1)-1) 6 ≤ 9 ∧
        carry (columnSum q (((K-1)-1)-1)) 7 = 0 ∧
        columnSum p (((K-1)-1)-1) 6 = 2 * columnSum q (((K-1)-1)-1) 6 + carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        16 ≤ columnSum p (((K-1)-1)-1) 6 ∧
        columnSum p (((K-1)-1)-1) 6 ≤ 18 ∧
        carry (columnSum p (((K-1)-1)-1)) 7 = 1 ∧
        columnSum d (((K-1)-1)-1) 6 + 19 = 2 * columnSum p (((K-1)-1)-1) 6 + carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        13 ≤ columnSum d (((K-1)-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        f13 = 1 ∧
        2 ≤ columnSum r16c ((K-1)-1) 6 ∧
        columnSum r16c ((K-1)-1) 6 ≤ 4 ∧
        carry (columnSum r16c ((K-1)-1)) 7 = 0 ∧
        columnSum q15c ((K-1)-1) 6 = 2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) ∧
        columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 9 ∧
        carry (columnSum q15c ((K-1)-1)) 7 = 0 ∧
        columnSum p14c ((K-1)-1) 6 = 2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ∧
        9 ≤ columnSum p14c ((K-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) 7 = 1 ∧
        columnSum a17c (((K-1)-1)-1) 6 + 19 = 2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        columnSum r16c ((K-1)-1) 6 = (columnSum a17c (((K-1)-1)-1) 6 + 1) % 10 + 1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ∧
        9 ≤ columnSum a17c (((K-1)-1)-1) 6 ∧
        columnSum a17c (((K-1)-1)-1) 6 ≤ 11 ∧
        carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        columnSum r16c ((K-1)-1) 6 + 7 = columnSum a17c (((K-1)-1)-1) 6 ∧
        carry (columnSum a17c (((K-1)-1)-1)) 7 = 1 ∧
        (columnSum d (((K-1)-1)-1) 6 = 14 ∨ columnSum d (((K-1)-1)-1) 6 = 15) ∧
        columnSum q (((K-1)-1)-1) 6 = 8 ∧
        columnSum p (((K-1)-1)-1) 6 = columnSum d (((K-1)-1)-1) 6 + 2 ∧
        (columnSum p (((K-1)-1)-1) 6 = 16 ∨ columnSum p (((K-1)-1)-1) 6 = 17) ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = columnSum d (((K-1)-1)-1) 6 - 14 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6 ∧
        (columnSum d (((K-1)-1)-1) 6 = 15 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0) ∧
        (columnSum a17c (((K-1)-1)-1) 6 = 9 → carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1) ∧
        columnSum v V 6 = 9 ∧
        carry (columnSum v V) 6 = 1 ∧
        carry (columnSum v V) 7 = 1 ∧
        carry (columnSum v V) (V-6) = 0 ∧
        carry (columnSum v V) (V-7) = 0 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧
        columnSum d (((K-1)-1)-1) 6 = 15 ∧
        columnSum p (((K-1)-1)-1) 6 = 17 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        columnSum a17c (((K-1)-1)-1) 6 = 11 ∧
        columnSum r16c ((K-1)-1) 6 = 4)))) ∧
    (DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c ∧
    e13 ≤ 1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13] ∧
    w17c = 1 ∧
    Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1) ∧
    4 ≤ (K-1)-1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 4 = [10,4,4,12] ∧
    (97 ≤ (t-14)+1 → 110 ≤ t) ∧
    97 ≤ (t-14)+1 ∧
    110 ≤ t) ∧
    ((DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c ∧
      (u17c=1 → v17c=1) ∧ u17c≤v17c) ∧ u17c=0) ∧
    (∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 ∧
        (f13 ≤ 1 ∧
         columnSum r16c ((K-1)-1) 5 = 1 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) = f13 ∧
         columnSum q15c ((K-1)-1) 5 = 2 + 2*f13 ∧
         columnSum p14c ((K-1)-1) 5 = 4 + 4*f13 ∧
         columnSum a17c (((K-1)-1)-1) 5 = 10 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum q15c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum p14c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum a17c (((K-1)-1)-1)) 6 = 1 ∧
         columnSum d (((K-1)-1)-1) 5 = 15 ∧
         carry (columnSum d (((K-1)-1)-1)) 6 = 1 ∧
         carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = f13 ∧
         (∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 ((t-18)-1)) p (((K-1)-1)-1) ∧
      Admissible (((K-1)-1)-1) (columnSum p (((K-1)-1)-1)) ∧
      12 ≤ (((K-1)-1)-1) ∧ 18 ≤ (t-18) ∧
      carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
      nextWidth (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum d (((K-1)-1)-1) i) ∧
      [columnSum p (((K-1)-1)-1) 0, columnSum p (((K-1)-1)-1) 1, columnSum p (((K-1)-1)-1) 2, columnSum p (((K-1)-1)-1) 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p (((K-1)-1)-1)) 0, carry (columnSum p (((K-1)-1)-1)) 1,
        carry (columnSum p (((K-1)-1)-1)) 2, carry (columnSum p (((K-1)-1)-1)) 3, carry (columnSum p (((K-1)-1)-1)) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p (((K-1)-1)-1) 4 = 9+e ∧
      carry (columnSum p (((K-1)-1)-1)) 5 = e ∧
      carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9) ∨
       (e = 1 ∧ columnSum d (((K-1)-1)-1) 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ (((K-1)-1)-1) ∧ 9 ≤ ((t-18)-1) ∧
      Canonical (orbit 196 ((t-18)-2)) q (((K-1)-1)-1) ∧
      Canonical (orbit 196 ((t-18)-3)) v V ∧
      Admissible (((K-1)-1)-1) (columnSum q (((K-1)-1)-1)) ∧ Admissible V (columnSum v V) ∧
      V+1 = (((K-1)-1)-1) ∧
      nextWidth (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      nextWidth (columnSum v V) V = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum p (((K-1)-1)-1) i) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum v V) V i = columnSum q (((K-1)-1)-1) i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q (((K-1)-1)-1)) V (((K-1)-1)-1) ∧
      [columnSum q (((K-1)-1)-1) 0, columnSum q (((K-1)-1)-1) 1, columnSum q (((K-1)-1)-1) 2, columnSum q (((K-1)-1)-1) 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q (((K-1)-1)-1)) 0, carry (columnSum q (((K-1)-1)-1)) 1, carry (columnSum q (((K-1)-1)-1)) 2,
        carry (columnSum q (((K-1)-1)-1)) 3, carry (columnSum q (((K-1)-1)-1)) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-2),
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-3), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ (((K-1)-1)-1) ∧ 11 ≤ ((t-18)-1) ∧
      columnSum q (((K-1)-1)-1) 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q (((K-1)-1)-1)) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = e ∧
        columnSum p (((K-1)-1)-1) 4 = 9+e ∧ carry (columnSum p (((K-1)-1)-1)) 5 = e) ∧
      12 ≤ (((K-1)-1)-1) ∧ 17 ≤ ((t-18)-1) ∧
      carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 0 ∧
      columnSum p (((K-1)-1)-1) 4 = 9 ∧ carry (columnSum p (((K-1)-1)-1)) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q (((K-1)-1)-1)) (columnSum p (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q (((K-1)-1)-1))
            (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q (((K-1)-1)-1))
          (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        i+4 < V ∧ 2*i < V ∧
        i = 5 ∧ columnSum v V 5 = 18 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        carry (columnSum q (((K-1)-1)-1)) 6 = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) 6 = 1 ∧
        8 ≤ columnSum q (((K-1)-1)-1) 6 ∧
        columnSum q (((K-1)-1)-1) 6 ≤ 9 ∧
        carry (columnSum q (((K-1)-1)-1)) 7 = 0 ∧
        columnSum p (((K-1)-1)-1) 6 = 2 * columnSum q (((K-1)-1)-1) 6 + carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        16 ≤ columnSum p (((K-1)-1)-1) 6 ∧
        columnSum p (((K-1)-1)-1) 6 ≤ 18 ∧
        carry (columnSum p (((K-1)-1)-1)) 7 = 1 ∧
        columnSum d (((K-1)-1)-1) 6 + 19 = 2 * columnSum p (((K-1)-1)-1) 6 + carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        13 ≤ columnSum d (((K-1)-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        f13 = 1 ∧
        2 ≤ columnSum r16c ((K-1)-1) 6 ∧
        columnSum r16c ((K-1)-1) 6 ≤ 4 ∧
        carry (columnSum r16c ((K-1)-1)) 7 = 0 ∧
        columnSum q15c ((K-1)-1) 6 = 2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) ∧
        columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 9 ∧
        carry (columnSum q15c ((K-1)-1)) 7 = 0 ∧
        columnSum p14c ((K-1)-1) 6 = 2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ∧
        9 ≤ columnSum p14c ((K-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) 7 = 1 ∧
        columnSum a17c (((K-1)-1)-1) 6 + 19 = 2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        columnSum r16c ((K-1)-1) 6 = (columnSum a17c (((K-1)-1)-1) 6 + 1) % 10 + 1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ∧
        9 ≤ columnSum a17c (((K-1)-1)-1) 6 ∧
        columnSum a17c (((K-1)-1)-1) 6 ≤ 11 ∧
        carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        columnSum r16c ((K-1)-1) 6 + 7 = columnSum a17c (((K-1)-1)-1) 6 ∧
        carry (columnSum a17c (((K-1)-1)-1)) 7 = 1 ∧
        (columnSum d (((K-1)-1)-1) 6 = 14 ∨ columnSum d (((K-1)-1)-1) 6 = 15) ∧
        columnSum q (((K-1)-1)-1) 6 = 8 ∧
        columnSum p (((K-1)-1)-1) 6 = columnSum d (((K-1)-1)-1) 6 + 2 ∧
        (columnSum p (((K-1)-1)-1) 6 = 16 ∨ columnSum p (((K-1)-1)-1) 6 = 17) ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = columnSum d (((K-1)-1)-1) 6 - 14 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6 ∧
        (columnSum d (((K-1)-1)-1) 6 = 15 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0) ∧
        (columnSum a17c (((K-1)-1)-1) 6 = 9 → carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1) ∧
        columnSum v V 6 = 9 ∧
        carry (columnSum v V) 6 = 1 ∧
        carry (columnSum v V) 7 = 1 ∧
        carry (columnSum v V) (V-6) = 0 ∧
        carry (columnSum v V) (V-7) = 0 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧
        columnSum d (((K-1)-1)-1) 6 = 15 ∧
        columnSum p (((K-1)-1)-1) 6 = 17 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        columnSum a17c (((K-1)-1)-1) 6 = 11 ∧
        columnSum r16c ((K-1)-1) 6 = 4 ∧
        110 ≤ t ∧
        24 ≤ V ∧
        [columnSum v V 0, columnSum v V 1, columnSum v V 2,
          columnSum v V 3, columnSum v V 4, columnSum v V 5, columnSum v V 6] =
        [10,4+9*a,7+9*b,4,9,18,9] ∧
        ∃ (u : Nat → Nat) (U : Nat),
          Canonical (orbit 196 (t-22)) u U ∧
          Admissible U (columnSum u U) ∧
          nextWidth (columnSum u U) U = V ∧
          (∀ j, j < V → nextColumns (columnSum u U) U j = columnSum v V j) ∧
          23 ≤ U ∧
          7 ≤ U ∧
          U = V ∧
          carry (columnSum u U) U = 0 ∧
          NongrowingTenFourSevenProfile (columnSum u U) U a b ∧
          FreeBitEarlierSevenCellProfile (columnSum u U) U a b ∧
          ∃ (z : Nat → Nat) (Z : Nat),
            Canonical (orbit 196 (t-23)) z Z ∧
            Admissible Z (columnSum z Z) ∧
            nextWidth (columnSum z Z) Z = U ∧
            (∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j) ∧
            4 ≤ Z ∧
            Z = U ∧
            carry (columnSum z Z) Z = 0 ∧
            FiveLeadingSelectedTripleProfile (columnSum z Z) (columnSum u U) Z ∧
            a = 0 ∧
            b = 0 ∧
            [columnSum u U 0,columnSum u U 1,columnSum u U 2,
              columnSum u U 3,columnSum u U 4,columnSum u U 5,columnSum u U 6] =
              [5,2,3,12,4,9,4] ∧
            [carry (columnSum u U) 0,carry (columnSum u U) 1,
              carry (columnSum u U) 2,carry (columnSum u U) 3,
              carry (columnSum u U) 4,carry (columnSum u U) 5,
              carry (columnSum u U) 6,carry (columnSum u U) 7] =
              [0,0,0,0,1,0,0,0] ∧
            [carry (columnSum u U) U,carry (columnSum u U) (U-1),
              carry (columnSum u U) (U-2),carry (columnSum u U) (U-3),
              carry (columnSum u U) (U-4),carry (columnSum u U) (U-5),
              carry (columnSum u U) (U-6),carry (columnSum u U) (U-7)] =
              [0,0,0,1,0,0,0,1] ∧
            [columnSum z Z 0,columnSum z Z 1,columnSum z Z 2,
              columnSum z Z 3,columnSum z Z 4,columnSum z Z 5,columnSum z Z 6] =
              [2,11,1,6,2,4,12] ∧
            [carry (columnSum z Z) 0,carry (columnSum z Z) 1,
              carry (columnSum z Z) 2,carry (columnSum z Z) 3,
              carry (columnSum z Z) 4,carry (columnSum z Z) 5,
              carry (columnSum z Z) 6,carry (columnSum z Z) 7] =
              [0,0,1,0,0,0,0,1] ∧
            [carry (columnSum z Z) Z,carry (columnSum z Z) (Z-1),
              carry (columnSum z Z) (Z-2),carry (columnSum z Z) (Z-3),
              carry (columnSum z Z) (Z-4),carry (columnSum z Z) (Z-5),
              carry (columnSum z Z) (Z-6),carry (columnSum z Z) (Z-7)] =
              [0,1,0,0,0,0,1,0] ∧
            ∃ (r : Nat → Nat) (R : Nat) (s : Nat → Nat) (S : Nat),
              Canonical (orbit 196 (t-24)) r R ∧
              Admissible R (columnSum r R) ∧
              nextWidth (columnSum r R) R = Z ∧
              (∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j) ∧
              Canonical (orbit 196 (t-25)) s S ∧
              Admissible S (columnSum s S) ∧
              nextWidth (columnSum s S) S = R ∧
              (∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j) ∧
              23 ≤ R ∧
              22 ≤ S ∧
              R = Z ∧
              S+1 = R ∧
              carry (columnSum r R) R = 0 ∧
              carry (columnSum s S) S = 1 ∧
              TwoElevenIncomingClockProfile (columnSum s S) (columnSum r R) S R ∧
              7 ≤ R ∧
              [columnSum r R 0,columnSum r R 1,columnSum r R 2,
                columnSum r R 3,columnSum r R 4,columnSum r R 5,columnSum r R 6] =
                [1,5,10,12,10,11,15] ∧
              [carry (columnSum r R) 0,carry (columnSum r R) 1,
                carry (columnSum r R) 2,carry (columnSum r R) 3,
                carry (columnSum r R) 4,carry (columnSum r R) 5,
                carry (columnSum r R) 6,carry (columnSum r R) 7] =
                [0,0,0,1,1,1,1,1] ∧
              [carry (columnSum r R) R,carry (columnSum r R) (R-1),
                carry (columnSum r R) (R-2),carry (columnSum r R) (R-3),
                carry (columnSum r R) (R-4),carry (columnSum r R) (R-5),
                carry (columnSum r R) (R-6),carry (columnSum r R) (R-7)] =
                [0,0,1,1,1,1,1,1] ∧
              ∃ sa sb sc sd se sf sg : Nat,
                sa ≤ 1 ∧ sb ≤ 1 ∧ sc ≤ 1 ∧ sd ≤ 1 ∧ se ≤ 1 ∧ sf ≤ 1 ∧ sg ≤ 1 ∧
                [columnSum s S 0,columnSum s S 1,columnSum s S 2,
                  columnSum s S 3,columnSum s S 4,columnSum s S 5,columnSum s S 6] =
                  [10,4+9*sa,6+9*sb,6+9*sc,4+9*sd,7+9*se,8+9*sf] ∧
                [carry (columnSum s S) 0,carry (columnSum s S) 1,
                  carry (columnSum s S) 2,carry (columnSum s S) 3,
                  carry (columnSum s S) 4,carry (columnSum s S) 5,
                  carry (columnSum s S) 6,carry (columnSum s S) 7] =
                  [0,1,sa,sb,sc,sd,se,sf] ∧
                [carry (columnSum s S) S,carry (columnSum s S) (S-1),
                  carry (columnSum s S) (S-2),carry (columnSum s S) (S-3),
                  carry (columnSum s S) (S-4),carry (columnSum s S) (S-5),
                  carry (columnSum s S) (S-6),carry (columnSum s S) (S-7)] =
                  [1,sa,sb,sc,sd,se,sf,sg] ∧
              ∃ (s1 : Nat → Nat) (S1 : Nat) (s2 : Nat → Nat) (S2 : Nat)
                (s3 : Nat → Nat) (S3 : Nat) (s4 : Nat → Nat) (S4 : Nat),
                Canonical (orbit 196 (t-26)) s1 S1 ∧
                Admissible S1 (columnSum s1 S1) ∧
                nextWidth (columnSum s1 S1) S1 = S ∧
                (∀ j, j < S → nextColumns (columnSum s1 S1) S1 j = columnSum s S j) ∧
                21 ≤ S1 ∧
                Canonical (orbit 196 (t-27)) s2 S2 ∧
                Admissible S2 (columnSum s2 S2) ∧
                nextWidth (columnSum s2 S2) S2 = S1 ∧
                (∀ j, j < S1 → nextColumns (columnSum s2 S2) S2 j = columnSum s1 S1 j) ∧
                20 ≤ S2 ∧
                Canonical (orbit 196 (t-28)) s3 S3 ∧
                Admissible S3 (columnSum s3 S3) ∧
                nextWidth (columnSum s3 S3) S3 = S2 ∧
                (∀ j, j < S2 → nextColumns (columnSum s3 S3) S3 j = columnSum s2 S2 j) ∧
                19 ≤ S3 ∧
                Canonical (orbit 196 (t-29)) s4 S4 ∧
                Admissible S4 (columnSum s4 S4) ∧
                nextWidth (columnSum s4 S4) S4 = S3 ∧
                (∀ j, j < S3 → nextColumns (columnSum s4 S4) S4 j = columnSum s3 S3 j) ∧
                18 ≤ S4 ∧
                sa = 0))) := by
  have hAll :=
    P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingSevenProfile.original88_retained_oldest_growing_seven_profile
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne
  obtain ⟨hPrior, hAge, hFirst, hSelected⟩ := hAll
  obtain ⟨d, hRetained001, hRetained002, hRetained003, hRetained004, hRetained005, hRetained006, hRetained007, hRetained008, hRetained009, hRetained010, hRetained011, hRetained012, hRetained013, hRetained014, hRetained015, hRetained016, hRetained017, hRetained018, hRetained019, hRetained020, hRetained021, hRetained022, hRetained023, hRetained024, hRetained025, hRetained026, hRetained027, hRetained028, p, e, f, hRetained032, hRetained033, hRetained034, hRetained035, hRetained036, hRetained037, hRetained038, hRetained039, hRetained040, hRetained041, hRetained042, hRetained043, hRetained044, hRetained045, hRetained046, hRetained047, hRetained048, hRetained049, hRetained050, q, v, V, a, b, c, h, hRetained058, hRetained059, hRetained060, hRetained061, hRetained062, hRetained063, hRetained064, hRetained065, hRetained066, hRetained067, hRetained068, hRetained069, hRetained070, hRetained071, hRetained072, hRetained073, hRetained074, hRetained075, hRetained076, hRetained077, hRetained078, hRetained079, hRetained080, hRetained081, hRetained082, hRetained083, hRetained084, hRetained085, hRetained086, hRetained087, hRetained088, hRetained089, hRetained090, hRetained091, hRetained092, hRetained093, hRetained094, hRetained095, i, hRetained097, hRetained098, hRetained099, hRetained100, hRetained101, hRetained102, hRetained103, hRetained104, hRetained105, hRetained106, hRetained107, hRetained108, hRetained109, hRetained110, hRetained111, hRetained112, hRetained113, hRetained114, hRetained115, hRetained116, hRetained117, hRetained118, hRetained119, hRetained120, hRetained121, hRetained122, hRetained123, hRetained124, hRetained125, hRetained126, hRetained127, hRetained128, hRetained129, hRetained130, hRetained131, hRetained132, hRetained133, hRetained134, hRetained135, hRetained136, hRetained137, hRetained138, hRetained139, hRetained140, hRetained141, hRetained142, hRetained143, hRetained144, hRetained145, hRetained146, hRetained147, hRetained148, hRetained149, hRetained150, hRetained151, hRetained152, hRetained153, hRetained154, hRetained155, hRetained156, hRetained157, hRetained158, hRetained159, hRetained160, u, U, hRetained163, hRetained164, hRetained165, hRetained166, hRetained167, hRetained168, hRetained169, hRetained170, hRetained171, hRetained172, z, Z, hRetained175, hRetained176, hRetained177, hRetained178, hRetained179, hRetained180, hRetained181, hRetained182, hRetained183, hRetained184, hUSeven, hULowEight, hUHighEight, hZCoefficients, hZLowEight, hZHighEight, r, R, s, S, hrCan, hrAdm, hrWidth, hrJoin, hsCan, hsAdm, hsWidth, hsJoin, hRLarge, hSLarge, hRZ, hSR, hrNG, hsG, hClock, hRSeven, hRCoefficients, hRLowEight, hRHighEight, sa, sb, sc, sd, se, sf, sg, hsa, hsb, hsc, hsd, hse, hsf, hsg, hSCoefficients, hSLowEight, hSHighEight⟩ := hSelected
  obtain ⟨s1, S1, s2, S2, s3, S3, s4, S4, hs1Can, hs1Adm, hs1Width, hs1Join, hS1Large, hs2Can, hs2Adm, hs2Width, hs2Join, hS2Large, hs3Can, hs3Adm, hs3Width, hs3Join, hS3Large, hs4Can, hs4Adm, hs4Width, hs4Join, hS4Large⟩ :=
    canonical_four_older_rows t S s hRetained158 hSLarge hsCan
  have hHead0 : columnSum s S 0 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hSCoefficients
  have hHead1 : columnSum s S 1 = 4+9*sa :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hSCoefficients
  have hHead2 : columnSum s S 2 = 6+9*sb :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hSCoefficients
  have hHead3 : columnSum s S 3 = 6+9*sc :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hSCoefficients
  have hFirstBitZero : sa = 0 := by
    by_cases hZero : sa = 0
    · exact hZero
    · have hOne : sa = 1 := by omega
      have hSecond : columnSum s S 1 = 13 := by omega
      have hFourth : columnSum s S 3 ≤ 16 := by omega
      exact False.elim
        (P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible.four_incoming_ten_thirteen_low_fourth_impossible
          (columnSum s4 S4) (columnSum s3 S3) (columnSum s2 S2)
          (columnSum s1 S1) (columnSum s S) S4 S3 S2 S1 S sb
          hs4Adm hs3Adm hs2Adm hs1Adm
          hs4Width hs3Width hs2Width hs1Width
          hs4Join hs3Join hs2Join hs1Join
          (by omega) hsb hHead0 hSecond hHead2 hFourth)
  exact ⟨hPrior, hAge, hFirst, d, hRetained001, hRetained002, hRetained003, hRetained004, hRetained005, hRetained006, hRetained007, hRetained008, hRetained009, hRetained010, hRetained011, hRetained012, hRetained013, hRetained014, hRetained015, hRetained016, hRetained017, hRetained018, hRetained019, hRetained020, hRetained021, hRetained022, hRetained023, hRetained024, hRetained025, hRetained026, hRetained027, hRetained028, p, e, f, hRetained032, hRetained033, hRetained034, hRetained035, hRetained036, hRetained037, hRetained038, hRetained039, hRetained040, hRetained041, hRetained042, hRetained043, hRetained044, hRetained045, hRetained046, hRetained047, hRetained048, hRetained049, hRetained050, q, v, V, a, b, c, h, hRetained058, hRetained059, hRetained060, hRetained061, hRetained062, hRetained063, hRetained064, hRetained065, hRetained066, hRetained067, hRetained068, hRetained069, hRetained070, hRetained071, hRetained072, hRetained073, hRetained074, hRetained075, hRetained076, hRetained077, hRetained078, hRetained079, hRetained080, hRetained081, hRetained082, hRetained083, hRetained084, hRetained085, hRetained086, hRetained087, hRetained088, hRetained089, hRetained090, hRetained091, hRetained092, hRetained093, hRetained094, hRetained095, i, hRetained097, hRetained098, hRetained099, hRetained100, hRetained101, hRetained102, hRetained103, hRetained104, hRetained105, hRetained106, hRetained107, hRetained108, hRetained109, hRetained110, hRetained111, hRetained112, hRetained113, hRetained114, hRetained115, hRetained116, hRetained117, hRetained118, hRetained119, hRetained120, hRetained121, hRetained122, hRetained123, hRetained124, hRetained125, hRetained126, hRetained127, hRetained128, hRetained129, hRetained130, hRetained131, hRetained132, hRetained133, hRetained134, hRetained135, hRetained136, hRetained137, hRetained138, hRetained139, hRetained140, hRetained141, hRetained142, hRetained143, hRetained144, hRetained145, hRetained146, hRetained147, hRetained148, hRetained149, hRetained150, hRetained151, hRetained152, hRetained153, hRetained154, hRetained155, hRetained156, hRetained157, hRetained158, hRetained159, hRetained160, u, U, hRetained163, hRetained164, hRetained165, hRetained166, hRetained167, hRetained168, hRetained169, hRetained170, hRetained171, hRetained172, z, Z, hRetained175, hRetained176, hRetained177, hRetained178, hRetained179, hRetained180, hRetained181, hRetained182, hRetained183, hRetained184, hUSeven, hULowEight, hUHighEight, hZCoefficients, hZLowEight, hZHighEight, r, R, s, S, hrCan, hrAdm, hrWidth, hrJoin, hsCan, hsAdm, hsWidth, hsJoin, hRLarge, hSLarge, hRZ, hSR, hrNG, hsG, hClock, hRSeven, hRCoefficients, hRLowEight, hRHighEight, sa, sb, sc, sd, se, sf, sg, hsa, hsb, hsc, hsd, hse, hsf, hsg, hSCoefficients, hSLowEight, hSHighEight, s1, S1, s2, S2, s3, S3, s4, S4, hs1Can, hs1Adm, hs1Width, hs1Join, hS1Large, hs2Can, hs2Adm, hs2Width, hs2Join, hS2Large, hs3Can, hs3Adm, hs3Width, hs3Join, hS3Large, hs4Can, hs4Adm, hs4Width, hs4Join, hS4Large, hFirstBitZero⟩

#print axioms original88_retained_oldest_growing_first_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestGrowingFirstBitZero
