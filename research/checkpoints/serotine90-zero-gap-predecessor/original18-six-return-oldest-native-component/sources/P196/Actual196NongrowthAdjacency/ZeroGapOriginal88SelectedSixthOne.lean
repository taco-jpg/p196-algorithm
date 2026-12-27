import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
The original full18 caller and all SAME parent data are retained.
Only the existing u17c=0 conclusion is strengthened. Its fixed physical
departure has d5=15 and v5=18. The next actual cells force the reflected
sixth d carry to one, hence the original f13 to one.
All room follows from the retained finite departure and K>=28.
No T>=110 premise, external forward row or new selector is introduced.
The selected Source35 definition remains f2aad; e725 is unchanged.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture

set_option autoImplicit false
set_option Elab.async false

theorem original88_retained_donor_sixth_parameter_one_of_first_bit_zero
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
        f13 = 1))) := by
  obtain ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, hSixth⟩ :=
    original88_retained_donor_sixth_departure_of_first_bit_zero
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c
      hK hRows he hPrefix hwOne
  refine ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, ?_⟩
  intro huZero
  obtain ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh, heZero, ha4nine, hx4two, hd4, hdh5, hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth, ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6, hdFifth, hdLow6, hdHigh6, dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen⟩ := hSixth huZero
  have exitWRoom : 6 < (((K-1)-1)-1) := by omega
  have exitVRoom : 6 < dep_V := by omega
  have exitVRoom5 : 5 < dep_V := by omega
  have exitProfileCopy := dep_hProfile
  rcases exitProfileCopy with ⟨_exitVLower, _exitVUpper,
    exitAlphaBound, exitBetaBound, exitGammaBound, _exitVLowNext,
    exitQLow6, _exitQValue, exitPValue, exitDValue, _exitCases⟩
  rw [hFirstFive] at exitAlphaBound exitBetaBound exitGammaBound
    exitQLow6 exitPValue exitDValue
  change carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ≤ 1 at exitAlphaBound
  change carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ≤ 1 at exitBetaBound
  change carry (columnSum dep_v dep_V) (dep_V-6) ≤ 1 at exitGammaBound
  change carry (columnSum dep_q (((K-1)-1)-1)) 6 = 0 at exitQLow6
  change columnSum dep_p (((K-1)-1)-1) 5 + 19 =
    2 * columnSum dep_v dep_V 5 +
      carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) at exitPValue
  change columnSum d (((K-1)-1)-1) 5 +
      10 * (carry (columnSum dep_p (((K-1)-1)-1)) 6 + 1) =
    2 * columnSum dep_p (((K-1)-1)-1) 5 +
      carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) at exitDValue
  have exitP5Upper := dep_hpa.2.2.1 5 (by omega)
  have exitP5Lower : 17 ≤ columnSum dep_p (((K-1)-1)-1) 5 := by omega
  have exitPLow6 : carry (columnSum dep_p (((K-1)-1)-1)) 6 = 1 := by
    change (columnSum dep_p (((K-1)-1)-1) 5 + carry (columnSum dep_p (((K-1)-1)-1)) 5) / 10 = 1
    omega
  have exitAlphaZero : carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 0 := by omega
  have exitBetaOne : carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 := by omega
  have exitClockCopy := dep_hclock
  rcases exitClockCopy with ⟨_, _, _, exitVG, exitQNG, _⟩
  have exitVIndex5 : dep_V-1-5 = dep_V-6 := by omega
  have exitDelay := folded_delay_update
    (columnSum dep_v dep_V) dep_V 5 exitVRoom5 dep_hvAdm.2.2.2.1
  rw [exitVIndex5, hOldestEighteen] at exitDelay
  change extended (columnSum dep_v dep_V) dep_V (dep_V-6) =
    (18 + carry (columnSum dep_v dep_V) (dep_V-6)) % 10 at exitDelay
  have exitDelayLower : 8 ≤ extended (columnSum dep_v dep_V) dep_V (dep_V-6) := by omega
  have exitEmission := folded_emission_overflow
    (columnSum dep_v dep_V) dep_V 6 exitVRoom exitVG
  rw [dep_hvq 6 exitWRoom] at exitEmission
  have exitQLower : 8 ≤ columnSum dep_q (((K-1)-1)-1) 6 := by omega
  have exitWIndex6 : (((K-1)-1)-1)-1-6 = (((K-1)-1)-1)-7 := by omega
  have exitQBack := (folded_carry_transition
    (columnSum dep_q (((K-1)-1)-1)) (((K-1)-1)-1) 6 exitWRoom dep_hqAdm.2.2.2.1).2
  rw [exitWIndex6, exitAlphaZero] at exitQBack
  have exitQUpper : columnSum dep_q (((K-1)-1)-1) 6 ≤ 9 := by omega
  have exitQLow7 : carry (columnSum dep_q (((K-1)-1)-1)) 7 = 0 := by
    change (columnSum dep_q (((K-1)-1)-1) 6 + carry (columnSum dep_q (((K-1)-1)-1)) 6) / 10 = 0
    omega
  have exitQP := next_column_no_overflow
    (columnSum dep_q (((K-1)-1)-1)) (((K-1)-1)-1) 6 exitWRoom dep_hqAdm.2.2.2.1 exitQNG
  rw [exitWIndex6] at exitQP
  change nextColumns (columnSum dep_q (((K-1)-1)-1)) (((K-1)-1)-1) 6 +
      10 * (carry (columnSum dep_q (((K-1)-1)-1)) 7 + carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-6)) =
    2 * columnSum dep_q (((K-1)-1)-1) 6 + carry (columnSum dep_q (((K-1)-1)-1)) 6 +
      carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) at exitQP
  rw [dep_hqp 6 exitWRoom, exitQLow7, exitAlphaZero, exitQLow6] at exitQP
  have exitPFormula : columnSum dep_p (((K-1)-1)-1) 6 =
      2 * columnSum dep_q (((K-1)-1)-1) 6 + carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) := by omega
  have exitPLower : 16 ≤ columnSum dep_p (((K-1)-1)-1) 6 := by omega
  have exitPUpper : columnSum dep_p (((K-1)-1)-1) 6 ≤ 18 :=
    dep_hpa.2.2.1 6 exitWRoom
  have exitPLow7 : carry (columnSum dep_p (((K-1)-1)-1)) 7 = 1 := by
    change (columnSum dep_p (((K-1)-1)-1) 6 + carry (columnSum dep_p (((K-1)-1)-1)) 6) / 10 = 1
    omega
  have exitPD := next_column_no_overflow
    (columnSum dep_p (((K-1)-1)-1)) (((K-1)-1)-1) 6 exitWRoom dep_hpa.2.2.2.1 dep_hpNG
  rw [exitWIndex6] at exitPD
  change nextColumns (columnSum dep_p (((K-1)-1)-1)) (((K-1)-1)-1) 6 +
      10 * (carry (columnSum dep_p (((K-1)-1)-1)) 7 + carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-6)) =
    2 * columnSum dep_p (((K-1)-1)-1) 6 + carry (columnSum dep_p (((K-1)-1)-1)) 6 +
      carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) at exitPD
  rw [dep_hpd 6 exitWRoom, exitPLow7, exitBetaOne, exitPLow6] at exitPD
  have exitDFormula : columnSum d (((K-1)-1)-1) 6 + 19 =
      2 * columnSum dep_p (((K-1)-1)-1) 6 + carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) := by omega
  have exitDLower : 13 ≤ columnSum d (((K-1)-1)-1) 6 := by omega
  have exitDHigh6Bound : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) hdAdm.2.2.1
      ((((K-1)-1)-1)-6) (Nat.sub_le (((K-1)-1)-1) 6)
  have exitDBack := (folded_carry_transition
    (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 6 exitWRoom hdAdm.2.2.2.1).2
  rw [exitWIndex6] at exitDBack
  have exitDHigh6 : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 := by omega
  have exitFOne : f13 = 1 := by omega
  exact ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh, heZero, ha4nine, hx4two, hd4, hdh5, hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth, ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6, hdFifth, hdLow6, hdHigh6, dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen,
    exitAlphaZero, exitBetaOne, exitQLow6, exitPLow6, exitQLower, exitQUpper, exitQLow7, exitPFormula, exitPLower, exitPUpper, exitPLow7, exitDFormula, exitDLower, exitDHigh6, exitFOne⟩

#print axioms original88_retained_donor_sixth_parameter_one_of_first_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthOne
