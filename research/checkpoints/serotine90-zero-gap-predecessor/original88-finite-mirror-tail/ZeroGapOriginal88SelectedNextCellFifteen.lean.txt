import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell
import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

/-!
SOURCE_ONLY_NATIVE_PENDING.
This full18 consumer retains all151 terms of the unchanged d1f140 result.
Within its existing u17c=0 branch, the SAME oldest growing row has v0=10,
v6=9 and low/high carry1/0 at7. The finite mirror-tail supplier forces
the actual q high7 carry to1, hence d6=15 and the stated SAME-row values.
There is no dependency on the separate conditional14 source628d.
No new caller, age, centre, future-row or realizability premise is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCellFifteen

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCell
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

set_option autoImplicit false
set_option Elab.async false

theorem original88_retained_donor_next_cell_fifteen_of_first_bit_zero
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
        carry (columnSum v V) (V-7) = 0 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧
        columnSum d (((K-1)-1)-1) 6 = 15 ∧
        columnSum p (((K-1)-1)-1) 6 = 17 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        columnSum a17c (((K-1)-1)-1) 6 = 11 ∧
        columnSum r16c ((K-1)-1) 6 = 4))) := by
  obtain ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, hNextCell⟩ :=
    original88_retained_donor_next_cell_of_first_bit_zero
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c
      hK hRows he hPrefix hwOne
  refine ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, ?_⟩
  intro huZero
  obtain ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh, heZero, ha4nine, hx4two, hd4, hdh5, hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth, ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6, hdFifth, hdLow6, hdHigh6, dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen, exitAlphaZero, exitBetaOne, exitQLow6, exitPLow6, exitQLower, exitQUpper, exitQLow7, exitPFormula, exitPLower, exitPUpper, exitPLow7, exitDFormula, exitDLower, exitDHigh6, exitFOne, cellRLower, cellRUpper, cellRLow7, cellSFormula, cellSRange, cellSLow7, cellTFormula, cellTLower, cellDLow7, cellAFormula, cellRFormula, cellALower, cellAUpper, cellAHigh6One, cellRA, cellALow7, cellDAlternatives, cellQEight, cellPNext, cellPAlternatives, cellQHigh7, cellPHigh7, cellD15High7Zero, cellA9High7One, cellVNine, cellVLow6, cellVLow7, cellVHigh6Zero, cellVHigh7Zero⟩ := hNextCell huZero
  have tailClockCopy := dep_hclock
  rcases tailClockCopy with ⟨_, _, _, tailVG, _, _⟩
  have tailVHead : columnSum dep_v dep_V 0 = 10 :=
    (List.cons.inj dep_hvHead).1
  have tailVNotNine : columnSum dep_v dep_V 0 ≠ 9 := by omega
  have tailQHigh7One : carry (columnSum dep_q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 :=
    growing_nine_mirror_boundary_forces_high_output_cut
      (columnSum dep_v dep_V) (columnSum dep_q (((K-1)-1)-1)) dep_V (((K-1)-1)-1) 7
      dep_hvAdm dep_hqAdm tailVG dep_hVQ dep_hvq
      (by decide) (by omega) tailVNotNine cellVNine cellVLow7 cellVHigh7Zero
  have tailDFifteen : columnSum d (((K-1)-1)-1) 6 = 15 := by omega
  have tailPSeventeen : columnSum dep_p (((K-1)-1)-1) 6 = 17 := by omega
  have tailPHigh7Zero : carry (columnSum dep_p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 := by omega
  have tailDHigh7Zero : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 :=
    cellD15High7Zero tailDFifteen
  have tailAEleven : columnSum a17c (((K-1)-1)-1) 6 = 11 := by omega
  have tailRFour : columnSum r16c ((K-1)-1) 6 = 4 := by omega
  exact ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh, heZero, ha4nine, hx4two, hd4, hdh5, hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth, ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6, hdFifth, hdLow6, hdHigh6, dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen, exitAlphaZero, exitBetaOne, exitQLow6, exitPLow6, exitQLower, exitQUpper, exitQLow7, exitPFormula, exitPLower, exitPUpper, exitPLow7, exitDFormula, exitDLower, exitDHigh6, exitFOne, cellRLower, cellRUpper, cellRLow7, cellSFormula, cellSRange, cellSLow7, cellTFormula, cellTLower, cellDLow7, cellAFormula, cellRFormula, cellALower, cellAUpper, cellAHigh6One, cellRA, cellALow7, cellDAlternatives, cellQEight, cellPNext, cellPAlternatives, cellQHigh7, cellPHigh7, cellD15High7Zero, cellA9High7One, cellVNine, cellVLow6, cellVLow7, cellVHigh6Zero, cellVHigh7Zero, tailQHigh7One, tailDFifteen, tailPSeventeen, tailPHigh7Zero, tailDHigh7Zero, tailAEleven, tailRFour⟩

#print axioms original88_retained_donor_next_cell_fifteen_of_first_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedNextCellFifteen
