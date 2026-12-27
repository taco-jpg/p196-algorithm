import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroIncomingProfile
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming

/-!
SOURCE_ONLY_UNCOMPILED.
The original18 caller and all191 selected return terms remain literal.
The canonical predecessors r at t-24 and s at t-25 are constructed from the
same retained z at t-23. Both complete physical joins are preserved.
Root's exact full10 supplier is applied once to those same s/r rows; its
TwoElevenIncomingClockProfile and all seven r coefficients/eight cuts remain.
The retained late110 and width23 facts discharge all time and room obligations.
No new caller age, row, carry, future edge, or occurrence premise is added.
The canonical predecessor helper is byte-exact from actual188 source2223.
No accepted clock source is rebuilt or replayed by this source packet.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroSecondIncomingProfile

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

theorem original88_retained_oldest_first_zero_second_incoming_profile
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
                [0,0,1,1,1,1,1,1]))) := by
  have hAll :=
    P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroIncomingProfile.original88_retained_oldest_first_zero_incoming_profile
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne
  obtain ⟨hPrior, hAge, hFirst, hSelected⟩ := hAll
  obtain ⟨d, hRetained001, hRetained002, hRetained003, hRetained004, hRetained005, hRetained006, hRetained007, hRetained008, hRetained009, hRetained010, hRetained011, hRetained012, hRetained013, hRetained014, hRetained015, hRetained016, hRetained017, hRetained018, hRetained019, hRetained020, hRetained021, hRetained022, hRetained023, hRetained024, hRetained025, hRetained026, hRetained027, hRetained028, p, e, f, hRetained032, hRetained033, hRetained034, hRetained035, hRetained036, hRetained037, hRetained038, hRetained039, hRetained040, hRetained041, hRetained042, hRetained043, hRetained044, hRetained045, hRetained046, hRetained047, hRetained048, hRetained049, hRetained050, q, v, V, a, b, c, h, hRetained058, hRetained059, hRetained060, hRetained061, hRetained062, hRetained063, hRetained064, hRetained065, hRetained066, hRetained067, hRetained068, hRetained069, hRetained070, hRetained071, hRetained072, hRetained073, hRetained074, hRetained075, hRetained076, hRetained077, hRetained078, hRetained079, hRetained080, hRetained081, hRetained082, hRetained083, hRetained084, hRetained085, hRetained086, hRetained087, hRetained088, hRetained089, hRetained090, hRetained091, hRetained092, hRetained093, hRetained094, hRetained095, i, hRetained097, hRetained098, hRetained099, hRetained100, hRetained101, hRetained102, hRetained103, hRetained104, hRetained105, hRetained106, hRetained107, hRetained108, hRetained109, hRetained110, hRetained111, hRetained112, hRetained113, hRetained114, hRetained115, hRetained116, hRetained117, hRetained118, hRetained119, hRetained120, hRetained121, hRetained122, hRetained123, hRetained124, hRetained125, hRetained126, hRetained127, hRetained128, hRetained129, hRetained130, hRetained131, hRetained132, hRetained133, hRetained134, hRetained135, hRetained136, hRetained137, hRetained138, hRetained139, hRetained140, hRetained141, hRetained142, hRetained143, hRetained144, hRetained145, hRetained146, hRetained147, hRetained148, hRetained149, hRetained150, hRetained151, hRetained152, hRetained153, hRetained154, hRetained155, hRetained156, hRetained157, hRetained158, hRetained159, hRetained160, u, U, hRetained163, hRetained164, hRetained165, hRetained166, hRetained167, hRetained168, hRetained169, hRetained170, hRetained171, hRetained172, z, Z, hRetained175, hRetained176, hRetained177, hRetained178, hRetained179, hRetained180, hRetained181, hRetained182, hRetained183, hRetained184, hUSeven, hULowEight, hUHighEight, hZCoefficients, hZLowEight, hZHighEight⟩ := hSelected
  have hLate : 110 ≤ t := hRetained158
  have hZLarge : 23 ≤ Z := by omega
  have hTimeR : (t-24)+1 = t-23 := by omega
  have hStepR : step (orbit 196 (t-24)) = orbit 196 (t-23) := by
    have h := (LychrelCertificates.orbit_add 196 (t-24) 1).symm
    simpa only [hTimeR] using h
  have hzStep : Canonical (step (orbit 196 (t-24))) z Z := by
    rw [hStepR]
    exact hRetained175
  obtain ⟨r, R, hrCan, hrAdm, hrWidth, hzr⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-24)) z Z
      (DecimalDigits.orbit_positive 196 (by decide) (t-24)) hzStep
  have hrJoin : ∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j := by
    intro j hj
    exact (hzr j hj).symm
  have hTimeS : (t-25)+1 = t-24 := by omega
  have hStepS : step (orbit 196 (t-25)) = orbit 196 (t-24) := by
    have h := (LychrelCertificates.orbit_add 196 (t-25) 1).symm
    simpa only [hTimeS] using h
  have hrStep : Canonical (step (orbit 196 (t-25))) r R := by
    rw [hStepS]
    exact hrCan
  obtain ⟨s, S, hsCan, hsAdm, hsWidth, hrs⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-25)) r R
      (DecimalDigits.orbit_positive 196 (by decide) (t-25)) hrStep
  have hsJoin : ∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j := by
    intro j hj
    exact (hrs j hj).symm
  have hOutWidth : 7 ≤ nextWidth (columnSum r R) R := by
    rw [hrWidth]
    omega
  have hrHead :
      [nextColumns (columnSum r R) R 0,nextColumns (columnSum r R) R 1,
        nextColumns (columnSum r R) R 2,nextColumns (columnSum r R) R 3,
        nextColumns (columnSum r R) R 4,nextColumns (columnSum r R) R 5,
        nextColumns (columnSum r R) R 6] = [2,11,1,6,2,4,12] := by
    rw [hrJoin 0 (by omega),hrJoin 1 (by omega),hrJoin 2 (by omega),
      hrJoin 3 (by omega),hrJoin 4 (by omega),hrJoin 5 (by omega),
      hrJoin 6 (by omega)]
    exact hZCoefficients
  have hIncoming :=
    two_incoming_two_eleven_one_six_two_four_twelve_profile
      (columnSum s S) (columnSum r R) S R
      hsAdm hrAdm hsWidth hsJoin hOutWidth hrHead
  obtain ⟨hClock,hRSeven,hRCoefficients,hRLowEight,hRHighEight⟩ := hIncoming
  have hSR : S+1 = R := hClock.2.2.1
  have hsG : carry (columnSum s S) S = 1 := hClock.2.2.2.1
  have hrNG : carry (columnSum r R) R = 0 := hClock.2.2.2.2.1
  have hRZ : R = Z := by
    simpa only [nextWidth, if_pos hrNG] using hrWidth
  have hRLarge : 23 ≤ R := by omega
  have hSLarge : 22 ≤ S := by omega
  exact ⟨hPrior, hAge, hFirst, d, hRetained001, hRetained002, hRetained003, hRetained004, hRetained005, hRetained006, hRetained007, hRetained008, hRetained009, hRetained010, hRetained011, hRetained012, hRetained013, hRetained014, hRetained015, hRetained016, hRetained017, hRetained018, hRetained019, hRetained020, hRetained021, hRetained022, hRetained023, hRetained024, hRetained025, hRetained026, hRetained027, hRetained028, p, e, f, hRetained032, hRetained033, hRetained034, hRetained035, hRetained036, hRetained037, hRetained038, hRetained039, hRetained040, hRetained041, hRetained042, hRetained043, hRetained044, hRetained045, hRetained046, hRetained047, hRetained048, hRetained049, hRetained050, q, v, V, a, b, c, h, hRetained058, hRetained059, hRetained060, hRetained061, hRetained062, hRetained063, hRetained064, hRetained065, hRetained066, hRetained067, hRetained068, hRetained069, hRetained070, hRetained071, hRetained072, hRetained073, hRetained074, hRetained075, hRetained076, hRetained077, hRetained078, hRetained079, hRetained080, hRetained081, hRetained082, hRetained083, hRetained084, hRetained085, hRetained086, hRetained087, hRetained088, hRetained089, hRetained090, hRetained091, hRetained092, hRetained093, hRetained094, hRetained095, i, hRetained097, hRetained098, hRetained099, hRetained100, hRetained101, hRetained102, hRetained103, hRetained104, hRetained105, hRetained106, hRetained107, hRetained108, hRetained109, hRetained110, hRetained111, hRetained112, hRetained113, hRetained114, hRetained115, hRetained116, hRetained117, hRetained118, hRetained119, hRetained120, hRetained121, hRetained122, hRetained123, hRetained124, hRetained125, hRetained126, hRetained127, hRetained128, hRetained129, hRetained130, hRetained131, hRetained132, hRetained133, hRetained134, hRetained135, hRetained136, hRetained137, hRetained138, hRetained139, hRetained140, hRetained141, hRetained142, hRetained143, hRetained144, hRetained145, hRetained146, hRetained147, hRetained148, hRetained149, hRetained150, hRetained151, hRetained152, hRetained153, hRetained154, hRetained155, hRetained156, hRetained157, hRetained158, hRetained159, hRetained160, u, U, hRetained163, hRetained164, hRetained165, hRetained166, hRetained167, hRetained168, hRetained169, hRetained170, hRetained171, hRetained172, z, Z, hRetained175, hRetained176, hRetained177, hRetained178, hRetained179, hRetained180, hRetained181, hRetained182, hRetained183, hRetained184, hUSeven, hULowEight, hUHighEight, hZCoefficients, hZLowEight, hZHighEight, r, R, s, S, hrCan, hrAdm, hrWidth, hrJoin, hsCan, hsAdm, hsWidth, hsJoin, hRLarge, hSLarge, hRZ, hSR, hrNG, hsG, hClock, hRSeven, hRCoefficients, hRLowEight, hRHighEight⟩

#print axioms original88_retained_oldest_first_zero_second_incoming_profile

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestFirstZeroSecondIncomingProfile
