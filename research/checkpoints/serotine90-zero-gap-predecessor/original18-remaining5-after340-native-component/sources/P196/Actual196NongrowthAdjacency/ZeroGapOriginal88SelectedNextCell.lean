import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne

/-!
SOURCE_ONLY_NATIVE_PENDING.
This separate full18 consumer retains every term of the selected sixth-one
result and strengthens only its existing u17c=0 branch. The next actual
cells force d6=14 or15, the earlier q6=8 and v6=9, and the physical
reflected-cut correlations. All original donor rows and joins remain SAME.
No new caller guard, age, width, future-row or realizability premise is used.
The parent82091 and the fixed six-module native route remain unchanged.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne

set_option autoImplicit false
set_option Elab.async false

set_option maxHeartbeats 2000000 in
theorem original88_retained_donor_next_cell_of_first_bit_zero
    (t K e13 f13 u17c v17c w17c H17c : Nat)
    (x13 p14c q15c r16c a17c : Nat → Nat)
    (hK : 28 ≤ K)
    (hRows : DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c)
    (he : e13 ≤ 1)
    (hPrefix : wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13])
    (hwOne : w17c = 1) :
    DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c ∧ columnSum p14c ((K-1)-1) 4 = 1 + 4 * e13 ∧ carry ( columnSum p14c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum p14c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = e13 ∧ columnSum q15c ((K-1)-1) 4 = 2 * e13 ∧ carry ( columnSum q15c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum q15c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum r16c ((K-1)-1) 4 = e13 ∧ carry ( columnSum r16c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum r16c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum a17c ( ((K-1)-1) - 1 ) 4 = 9 + e13 ∧ carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) 5 = 1 ∧ ( e13 = 0 → carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) ( ( ((K-1)-1) - 1 ) - 5 ) = 1 ) ∧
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
        carry (columnSum v V) (V-7) = 0))) := by
  obtain ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, hSixthOne⟩ :=
    original88_retained_donor_sixth_parameter_one_of_first_bit_zero
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c
      hK hRows he hPrefix hwOne
  refine ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, ?_⟩
  intro huZero
  obtain ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh, heZero, ha4nine, hx4two, hd4, hdh5, hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth, ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6, hdFifth, hdLow6, hdHigh6, dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen, exitAlphaZero, exitBetaOne, exitQLow6, exitPLow6, exitQLower, exitQUpper, exitQLow7, exitPFormula, exitPLower, exitPUpper, exitPLow7, exitDFormula, exitDLower, exitDHigh6, exitFOne⟩ := hSixthOne huZero
  have cellLRoom : 6 < ((K-1)-1) := by omega
  have cellWRoom : 6 < (((K-1)-1)-1) := by omega
  have cellVRoom : 6 < dep_V := by omega
  have cellLIndex6 : ((K-1)-1)-1-6 = ((K-1)-1)-7 := by omega
  have cellWIndex6 : (((K-1)-1)-1)-1-6 = (((K-1)-1)-1)-7 := by omega
  have cellWIndex5 : (((K-1)-1)-1)-1-5 = (((K-1)-1)-1)-6 := by omega
  have cellVIndex6 : dep_V-1-6 = dep_V-7 := by omega
  have cellVIndex5 : dep_V-1-5 = dep_V-6 := by omega
  have cellRowsCopy := hRowsOld
  obtain ⟨cellP14Can, cellP14NG, _cellP14Width, _cellP14Head,
    _cellP14Low, _cellP14High, _cellP14Digits, cellP14Columns,
    cellQ15Can, cellQ15NG, _cellQ15Width, _cellQ15Head,
    _cellQ15Low, _cellQ15High, _cellQ15Digits, cellQ15Columns,
    cellR16Can, cellR16NG, _cellR16Width, _cellR16Head,
    _cellR16Low, _cellR16High, _cellR16Digits, cellR16Columns,
    cellA17Can, cellA17G, _cellA17Width, _cellA17Head,
    _cellA17Low, _cellA17High, _cellA17Digits, cellA17Columns,
    _cellU, _cellV, _cellW, _cellH, _cellWV, _cellWH⟩ := cellRowsCopy
  have cellP14Adm := NormalizationBridge.canonical_admissible _ _ _ cellP14Can
  have cellQ15Adm := NormalizationBridge.canonical_admissible _ _ _ cellQ15Can
  have cellR16Adm := NormalizationBridge.canonical_admissible _ _ _ cellR16Can
  have cellA17Adm := NormalizationBridge.canonical_admissible _ _ _ cellA17Can
  have cellRHigh7Bound : carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum r16c ((K-1)-1)) ((K-1)-1) cellR16Adm.2.2.1
      (((K-1)-1)-7) (Nat.sub_le ((K-1)-1) 7)
  have cellSHigh7Bound : carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum q15c ((K-1)-1)) ((K-1)-1) cellQ15Adm.2.2.1
      (((K-1)-1)-7) (Nat.sub_le ((K-1)-1) 7)
  have cellTHigh7Bound : carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum p14c ((K-1)-1)) ((K-1)-1) cellP14Adm.2.2.1
      (((K-1)-1)-7) (Nat.sub_le ((K-1)-1) 7)
  have cellDHigh7Bound : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) hdAdm.2.2.1
      ((((K-1)-1)-1)-7) (Nat.sub_le (((K-1)-1)-1) 7)
  have cellAHigh6Bound : carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) cellA17Adm.2.2.1
      ((((K-1)-1)-1)-6) (Nat.sub_le (((K-1)-1)-1) 6)
  have cellAHigh7Bound : carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) cellA17Adm.2.2.1
      ((((K-1)-1)-1)-7) (Nat.sub_le (((K-1)-1)-1) 7)
  have cellQHigh7Bound : carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum dep_q (((K-1)-1)-1)) (((K-1)-1)-1) dep_hqAdm.2.2.1
      ((((K-1)-1)-1)-7) (Nat.sub_le (((K-1)-1)-1) 7)
  have cellPHigh7Bound : carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ≤ 1 :=
    carry_bounded (columnSum dep_p (((K-1)-1)-1)) (((K-1)-1)-1) dep_hpa.2.2.1
      ((((K-1)-1)-1)-7) (Nat.sub_le (((K-1)-1)-1) 7)
  have cellVHigh6Bound : carry (columnSum dep_v dep_V) (dep_V-6) ≤ 1 :=
    carry_bounded (columnSum dep_v dep_V) dep_V dep_hvAdm.2.2.1
      (dep_V-6) (Nat.sub_le dep_V 6)
  have cellVHigh7Bound : carry (columnSum dep_v dep_V) (dep_V-7) ≤ 1 :=
    carry_bounded (columnSum dep_v dep_V) dep_V dep_hvAdm.2.2.1
      (dep_V-7) (Nat.sub_le dep_V 7)
  have cellTHigh6 : carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) = 1 := by omega
  have cellRBack := (folded_carry_transition
    (columnSum r16c ((K-1)-1)) ((K-1)-1) 6 cellLRoom cellR16Adm.2.2.2.1).2
  rw [cellLIndex6, hAlphaZero] at cellRBack
  have cellRRange : columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) ≤ 9 := by omega
  have cellRLow7 : carry (columnSum r16c ((K-1)-1)) 7 = 0 := by
    change (columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) 6) / 10 = 0
    omega
  have cellSBack := (folded_carry_transition
    (columnSum q15c ((K-1)-1)) ((K-1)-1) 6 cellLRoom cellQ15Adm.2.2.2.1).2
  rw [cellLIndex6, hBetaZero] at cellSBack
  have cellSRange : columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 9 := by omega
  have cellSLow7 : carry (columnSum q15c ((K-1)-1)) 7 = 0 := by
    change (columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) 6) / 10 = 0
    omega
  have cellTBack := (folded_carry_transition
    (columnSum p14c ((K-1)-1)) ((K-1)-1) 6 cellLRoom cellP14Adm.2.2.2.1).2
  rw [cellLIndex6, cellTHigh6] at cellTBack
  have cellTLower : 9 ≤ columnSum p14c ((K-1)-1) 6 := by omega
  have cellRS := next_column_no_overflow
    (columnSum r16c ((K-1)-1)) ((K-1)-1) 6 cellLRoom cellR16Adm.2.2.2.1 cellR16NG
  rw [cellLIndex6] at cellRS
  change nextColumns (columnSum r16c ((K-1)-1)) ((K-1)-1) 6 +
      10 * (carry (columnSum r16c ((K-1)-1)) 7 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6)) =
    2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) at cellRS
  rw [cellR16Columns 6 cellLRoom, cellRLow7, hAlphaZero, hr16Low6] at cellRS
  have cellSFormula : columnSum q15c ((K-1)-1) 6 = 2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) := by omega
  have cellST := next_column_no_overflow
    (columnSum q15c ((K-1)-1)) ((K-1)-1) 6 cellLRoom cellQ15Adm.2.2.2.1 cellQ15NG
  rw [cellLIndex6] at cellST
  change nextColumns (columnSum q15c ((K-1)-1)) ((K-1)-1) 6 +
      10 * (carry (columnSum q15c ((K-1)-1)) 7 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6)) =
    2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) at cellST
  rw [cellQ15Columns 6 cellLRoom, cellSLow7, hBetaZero, hq15Low6] at cellST
  have cellTFormula : columnSum p14c ((K-1)-1) 6 = 2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) := by omega
  have cellRLower : 2 ≤ columnSum r16c ((K-1)-1) 6 := by omega
  have cellRUpper : columnSum r16c ((K-1)-1) 6 ≤ 4 := by omega
  have cellDUpper := hdAdm.2.2.1 6 cellWRoom
  have cellDLow7 : carry (columnSum d (((K-1)-1)-1)) 7 = 1 := by
    change (columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) 6) / 10 = 1
    omega
  have cellDA := next_column_no_overflow
    (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 6 cellWRoom hdAdm.2.2.2.1 hdNG
  rw [cellWIndex6] at cellDA
  change nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 6 +
      10 * (carry (columnSum d (((K-1)-1)-1)) 7 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6)) =
    2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) at cellDA
  rw [hda 6 cellWRoom, cellDLow7, exitDHigh6, hdLow6] at cellDA
  have cellAFormula : columnSum a17c (((K-1)-1)-1) 6 + 19 = 2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) := by omega
  have cellA5Eleven : columnSum a17c (((K-1)-1)-1) 5 = 11 := by omega
  have cellADelay := folded_delay_update
    (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) 5 (by omega) cellA17Adm.2.2.2.1
  rw [cellWIndex5, cellA5Eleven] at cellADelay
  change extended (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) ((((K-1)-1)-1)-6) =
    (11 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6)) % 10 at cellADelay
  have cellADelayExact : extended (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) ((((K-1)-1)-1)-6) =
      1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) := by omega
  have cellAEmission := folded_emission_overflow
    (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) 6 cellWRoom cellA17G
  rw [cellA17Columns 6 cellLRoom, ha17Low6] at cellAEmission
  have cellRFormula : columnSum r16c ((K-1)-1) 6 = (columnSum a17c (((K-1)-1)-1) 6 + 1) % 10 + 1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) := by omega
  have cellABack := (folded_carry_transition
    (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) 6 cellWRoom cellA17Adm.2.2.2.1).2
  rw [cellWIndex6] at cellABack
  have cellAUpper18 := cellA17Adm.2.2.1 6 cellWRoom
  have cellALower : 9 ≤ columnSum a17c (((K-1)-1)-1) 6 := by omega
  have cellAUpper : columnSum a17c (((K-1)-1)-1) 6 ≤ 11 := by omega
  have cellAHigh6One : carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 := by omega
  have cellRA : columnSum r16c ((K-1)-1) 6 + 7 = columnSum a17c (((K-1)-1)-1) 6 := by omega
  have cellALow7 : carry (columnSum a17c (((K-1)-1)-1)) 7 = 1 := by
    change (columnSum a17c (((K-1)-1)-1) 6 + carry (columnSum a17c (((K-1)-1)-1)) 6) / 10 = 1
    omega
  have cellDAlternatives : (columnSum d (((K-1)-1)-1) 6 = 14 ∨ columnSum d (((K-1)-1)-1) 6 = 15) := by omega
  have cellQEight : columnSum dep_q (((K-1)-1)-1) 6 = 8 := by omega
  have cellPNext : columnSum dep_p (((K-1)-1)-1) 6 = columnSum d (((K-1)-1)-1) 6 + 2 := by omega
  have cellPAlternatives : columnSum dep_p (((K-1)-1)-1) 6 = 16 ∨ columnSum dep_p (((K-1)-1)-1) 6 = 17 := by omega
  have cellQHigh7 : carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = columnSum d (((K-1)-1)-1) 6 - 14 := by omega
  have cellPHigh7 : carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6 := by omega
  have cellD15High7Zero : columnSum d (((K-1)-1)-1) 6 = 15 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 := by
    intro hD15
    omega
  have cellA9High7One : columnSum a17c (((K-1)-1)-1) 6 = 9 → carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 := by
    intro hA9
    omega
  have cellProfileCopy := dep_hProfile
  rcases cellProfileCopy with ⟨_, _, _, _, _, cellVLow6, _, _, _, _, _⟩
  rw [hFirstFive] at cellVLow6
  change carry (columnSum dep_v dep_V) 6 = 1 at cellVLow6
  have cellClockCopy := dep_hclock
  rcases cellClockCopy with ⟨_, _, _, cellVG, _, _⟩
  have cellVDelay := folded_delay_update
    (columnSum dep_v dep_V) dep_V 5 (by omega) dep_hvAdm.2.2.2.1
  rw [cellVIndex5, hOldestEighteen] at cellVDelay
  change extended (columnSum dep_v dep_V) dep_V (dep_V-6) =
    (18 + carry (columnSum dep_v dep_V) (dep_V-6)) % 10 at cellVDelay
  have cellVDelayExact : extended (columnSum dep_v dep_V) dep_V (dep_V-6) =
      8 + carry (columnSum dep_v dep_V) (dep_V-6) := by omega
  have cellVEmission := folded_emission_overflow
    (columnSum dep_v dep_V) dep_V 6 cellVRoom cellVG
  rw [dep_hvq 6 cellWRoom, cellVLow6] at cellVEmission
  have cellVUpper := dep_hvAdm.2.2.1 6 cellVRoom
  have cellVHigh6Zero : carry (columnSum dep_v dep_V) (dep_V-6) = 0 := by omega
  have cellVNine : columnSum dep_v dep_V 6 = 9 := by omega
  have cellVBack := (folded_carry_transition
    (columnSum dep_v dep_V) dep_V 6 cellVRoom dep_hvAdm.2.2.2.1).2
  rw [cellVIndex6, cellVHigh6Zero, cellVNine] at cellVBack
  have cellVHigh7Zero : carry (columnSum dep_v dep_V) (dep_V-7) = 0 := by omega
  have cellVLow7 : carry (columnSum dep_v dep_V) 7 = 1 := by
    change (columnSum dep_v dep_V 6 + carry (columnSum dep_v dep_V) 6) / 10 = 1
    omega
  exact ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh, heZero, ha4nine, hx4two, hd4, hdh5, hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth, ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6, hdFifth, hdLow6, hdHigh6, dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen, exitAlphaZero, exitBetaOne, exitQLow6, exitPLow6, exitQLower, exitQUpper, exitQLow7, exitPFormula, exitPLower, exitPUpper, exitPLow7, exitDFormula, exitDLower, exitDHigh6, exitFOne,
    cellRLower, cellRUpper, cellRLow7, cellSFormula, cellSRange, cellSLow7, cellTFormula, cellTLower, cellDLow7, cellAFormula, cellRFormula, cellALower, cellAUpper, cellAHigh6One, cellRA, cellALow7, cellDAlternatives, cellQEight, cellPNext, cellPAlternatives, cellQHigh7, cellPHigh7, cellD15High7Zero, cellA9High7One, cellVNine, cellVLow6, cellVLow7, cellVHigh6Zero, cellVHigh7Zero⟩

#print axioms original88_retained_donor_next_cell_of_first_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell
