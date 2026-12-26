import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero
import P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture

/-!
SOURCE_ONLY_NATIVE_PENDING.
The original full18 caller and all fourteen parent result terms remain
literal. The added branch is still guarded only by the original u17c = 0.
It specializes the SAME sixth cells using the supplied x13 prefix, retains
the SAME returned d, and applies the accepted first-departure endpoint
to d at t-18. No T>=110 premise or fresh representative is introduced.
K>=28 supplies all active-cell room. The accepted departure result derives
18<=t-18 internally; its exact predecessor times remain (t-18)-1, (t-18)-2, and (t-18)-3.
The selected Source35 definition is f2aad, not historical babc.
The private zero-port cell proof is copied literally from source bb048f.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero
open P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture

set_option autoImplicit false
set_option Elab.async false

private theorem nongrowing_zero_port_cell
    (a : Nat → Nat) (W i : Nat)
    (ha : Admissible W a) (hi : i < W)
    (hNG : carry a W = 0)
    (hLow : carry a i = 0) (hHigh : carry a (W-i) = 0) :
    a i + carry a (W-(i+1)) ≤ 9 ∧
    carry a (i+1) = 0 ∧
    nextColumns a W i = 2 * a i + carry a (W-(i+1)) := by
  have hback := (folded_carry_transition a W i hi ha.2.2.2.1).2
  have hindex : W-1-i = W-(i+1) := by omega
  have hbackZero : 0 = (a i + carry a (W-(i+1))) / 10 := by
    simpa only [hHigh, hindex] using hback
  have hRange : a i + carry a (W-(i+1)) ≤ 9 := by omega
  have hNextLow : carry a (i+1) = 0 := by
    change (a i + carry a i) / 10 = 0
    omega
  have hemit := next_column_no_overflow a W i hi ha.2.2.2.1 hNG
  have hOut : nextColumns a W i = 2 * a i + carry a (W-(i+1)) := by
    simpa only [hNextLow, hHigh, hLow, hindex,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hemit
  exact ⟨hRange, hNextLow, hOut⟩


theorem original88_retained_donor_sixth_departure_of_first_bit_zero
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
        i = 5 ∧ columnSum v V 5 = 18))) := by
  obtain ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected⟩ :=
    original88_retained_donor_fifth_zero_of_first_bit_zero
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c
      hK hRows he hPrefix hwOne
  refine ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected, ?_⟩
  intro huZero
  obtain ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh,
    heZero, ha4nine, hx4two, hd4, hdh5⟩ := hSelected huZero
  have hL7 : 7 ≤ ((K-1)-1) := by omega
  have hW6 : 6 ≤ (((K-1)-1)-1) := by omega
  have hRowsCopy := hRowsOld
  obtain ⟨hp14Can, hp14NG, _hp14Width, _hp14Head, _hp14Low, _hp14High,
    _hp14Digits, hp14Columns,
    hq15Can, hq15NG, _hq15Width, _hq15Head, _hq15Low, _hq15High,
    _hq15Digits, hq15Columns,
    hr16Can, hr16NG, _hr16Width, _hr16Head, _hr16Low, _hr16High,
    _hr16Digits, hr16Columns,
    ha17Can, ha17G, _ha17Width, _ha17Head, _ha17Low, _ha17High,
    _ha17Digits, ha17Columns,
    _hu, _hv, _hw, _hH, _hwv, _hwH⟩ := hRowsCopy
  have hp14Adm := NormalizationBridge.canonical_admissible _ _ _ hp14Can
  have hq15Adm := NormalizationBridge.canonical_admissible _ _ _ hq15Can
  have hr16Adm := NormalizationBridge.canonical_admissible _ _ _ hr16Can
  have ha17Adm := NormalizationBridge.canonical_admissible _ _ _ ha17Can
  have hp14High5Zero : carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-5) = 0 := by omega
  obtain ⟨hr16Range, hr16Low6, hr16Output⟩ :=
    nongrowing_zero_port_cell (columnSum r16c ((K-1)-1)) ((K-1)-1) 5
      hr16Adm (by omega) hr16NG hr16Low5 hr16High5
  obtain ⟨hq15Range, hq15Low6, hq15Output⟩ :=
    nongrowing_zero_port_cell (columnSum q15c ((K-1)-1)) ((K-1)-1) 5
      hq15Adm (by omega) hq15NG hq15Low5 hq15High5
  obtain ⟨hp14Range, hp14Low6, hp14Output⟩ :=
    nongrowing_zero_port_cell (columnSum p14c ((K-1)-1)) ((K-1)-1) 5
      hp14Adm (by omega) hp14NG hp14Low5 hp14High5Zero
  change columnSum r16c ((K-1)-1) 5 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) ≤ 9 at hr16Range
  change carry (columnSum r16c ((K-1)-1)) 6 = 0 at hr16Low6
  change nextColumns (columnSum r16c ((K-1)-1)) ((K-1)-1) 5 =
    2 * columnSum r16c ((K-1)-1) 5 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) at hr16Output
  change columnSum q15c ((K-1)-1) 5 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) ≤ 9 at hq15Range
  change carry (columnSum q15c ((K-1)-1)) 6 = 0 at hq15Low6
  change nextColumns (columnSum q15c ((K-1)-1)) ((K-1)-1) 5 =
    2 * columnSum q15c ((K-1)-1) 5 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) at hq15Output
  change columnSum p14c ((K-1)-1) 5 + carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) ≤ 9 at hp14Range
  change carry (columnSum p14c ((K-1)-1)) 6 = 0 at hp14Low6
  change nextColumns (columnSum p14c ((K-1)-1)) ((K-1)-1) 5 =
    2 * columnSum p14c ((K-1)-1) 5 + carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) at hp14Output
  have h16To15 : columnSum q15c ((K-1)-1) 5 =
      2 * columnSum r16c ((K-1)-1) 5 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) :=
    (hr16Columns 5 (by omega)).symm.trans hr16Output
  have h15To14 : columnSum p14c ((K-1)-1) 5 =
      2 * columnSum q15c ((K-1)-1) 5 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) :=
    (hq15Columns 5 (by omega)).symm.trans hq15Output
  have h14To13 : columnSum x13 ((K-1)-1) 5 =
      2 * columnSum p14c ((K-1)-1) 5 + carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) :=
    (hp14Columns 5 (by omega)).symm.trans hp14Output
  have hAlpha : carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum r16c ((K-1)-1)) ((K-1)-1) hr16Adm.2.2.1
      (((K-1)-1)-6) (Nat.sub_le ((K-1)-1) 6)
  have hBeta : carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum q15c ((K-1)-1)) ((K-1)-1) hq15Adm.2.2.1
      (((K-1)-1)-6) (Nat.sub_le ((K-1)-1) 6)
  have hGamma : carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum p14c ((K-1)-1)) ((K-1)-1) hp14Adm.2.2.1
      (((K-1)-1)-6) (Nat.sub_le ((K-1)-1) 6)
  have hTopList : [columnSum x13 ((K-1)-1) 0, columnSum x13 ((K-1)-1) 1,
      columnSum x13 ((K-1)-1) 2, columnSum x13 ((K-1)-1) 3,
      columnSum x13 ((K-1)-1) 4, columnSum x13 ((K-1)-1) 5] =
      [10,4,4,12,2+9*e13,8+9*f13] := hPrefix
  have hTop5 : columnSum x13 ((K-1)-1) 5 = 8+9*f13 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hTopList
  have hf13Bound : f13 ≤ 1 := by omega
  have hX : columnSum r16c ((K-1)-1) 5 = 1 + f13 := by omega
  have hAlphaZero : carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) = 0 := by omega
  have hBetaZero : carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) = 0 := by omega
  have hGammaF : carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) = f13 := by omega
  have hq15Fifth : columnSum q15c ((K-1)-1) 5 = 2 + 2*f13 := by omega
  have hp14Fifth : columnSum p14c ((K-1)-1) 5 = 4 + 4*f13 := by omega
  have ha17High5One : carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 :=
    ha17High5 heZero
  have ha17High6Bound : carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) ha17Adm.2.2.1
      ((((K-1)-1)-1)-6) (Nat.sub_le (((K-1)-1)-1) 6)
  have hAIndex4 : (((K-1)-1)-1)-1-4 = (((K-1)-1)-1)-5 := by omega
  have hADelay := folded_delay_update
    (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) 4 (by omega) ha17Adm.2.2.2.1
  have hADelayZero : extended (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) ((((K-1)-1)-1)-5) = 0 := by
    simpa only [show 4+1=5 from rfl, hAIndex4, ha4nine, ha17High5One] using hADelay
  have hAEmission := folded_emission_overflow
    (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) 5 (by omega) ha17G
  rw [ha17Columns 5 (by omega), ha17Low5, hADelayZero, Nat.add_zero] at hAEmission
  have hABack := (folded_carry_transition
    (columnSum a17c (((K-1)-1)-1)) (((K-1)-1)-1) 5 (by omega) ha17Adm.2.2.2.1).2
  have hAIndex5 : (((K-1)-1)-1)-1-5 = (((K-1)-1)-1)-6 := by omega
  rw [hAIndex5, ha17High5One] at hABack
  have ha17FifthBound := ha17Adm.2.2.1 5 (by omega)
  have ha17Fifth : columnSum a17c (((K-1)-1)-1) 5 = 10 + f13 := by omega
  have ha17Low6 : carry (columnSum a17c (((K-1)-1)-1)) 6 = 1 := by
    change (columnSum a17c (((K-1)-1)-1) 5 + carry (columnSum a17c (((K-1)-1)-1)) 5) / 10 = 1
    omega
  have hdLow4 : carry (columnSum d (((K-1)-1)-1)) 4 = 0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hdLow
  have hdLow5 : carry (columnSum d (((K-1)-1)-1)) 5 = 0 := by
    change (columnSum d (((K-1)-1)-1) 4 + carry (columnSum d (((K-1)-1)-1)) 4) / 10 = 0
    rw [hd4, hdLow4]
  have hdHigh6Bound : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ≤ 1 :=
    carry_bounded (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) hdAdm.2.2.1
      ((((K-1)-1)-1)-6) (Nat.sub_le (((K-1)-1)-1) 6)
  have hDIndex5 : (((K-1)-1)-1)-1-5 = (((K-1)-1)-1)-6 := by omega
  have hDBack := (folded_carry_transition
    (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 5 (by omega) hdAdm.2.2.2.1).2
  rw [hDIndex5, hdh5] at hDBack
  have hDEmission := folded_emission_no_overflow
    (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 5 (by omega) hdAdm.2.2.2.1 hdNG
  rw [hda 5 (by omega), hdLow5, hDIndex5, Nat.add_zero] at hDEmission
  have hdFifthBound := hdAdm.2.2.1 5 (by omega)
  have hdFifth : columnSum d (((K-1)-1)-1) 5 = 15 := by omega
  have hdHigh6 : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = f13 := by omega
  have hdLow6 : carry (columnSum d (((K-1)-1)-1)) 6 = 1 := by
    change (columnSum d (((K-1)-1)-1) 5 + carry (columnSum d (((K-1)-1)-1)) 5) / 10 = 1
    rw [hdFifth, hdLow5]
  have hd0 : columnSum d (((K-1)-1)-1) 0 = 5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hdPrefix
  have hd1 : columnSum d (((K-1)-1)-1) 1 = 2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hdPrefix
  have hd2 : columnSum d (((K-1)-1)-1) 2 = 7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hdPrefix
  have hd3 : columnSum d (((K-1)-1)-1) 3 = 9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hdPrefix
  obtain ⟨dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle⟩ :=
    actual196_five_two_seven_nine_first_departure
      (t-18) d (((K-1)-1)-1) hd (by omega) hd0 hd1 hd2 hd3
  have hFirstFive : dep_i = 5 := by
    by_cases hLater : 5 < dep_i
    · have hEarlierNine : columnSum d (((K-1)-1)-1) 5 = 9 :=
        (dep_hEarlier 5 (by omega) hLater).2.2.2.1
      omega
    · omega
  have hDepartureD : columnSum d (((K-1)-1)-1) dep_i = 15 := by
    simpa only [hFirstFive] using hdFifth
  have hOldestEighteen : columnSum dep_v dep_V 5 = 18 := by
    have hProfileCopy := dep_hProfile
    rcases hProfileCopy with ⟨_hLower, _hUpper, hAlphaBound, hBetaBound,
      _hGammaBound, _hVNext, _hQNext, _hQValue, _hPValue, _hDValue, hCases⟩
    rcases hCases with h14 | h15 | h16 | h17 | h18
    · rcases h14 with ⟨_hv14, _hq4, hSplit⟩
      rcases hSplit with hZero | hOne
      · rcases hZero with ⟨_ha0, _hp9, _hl0, _hb1, hd9⟩
        omega
      · rcases hOne with ⟨_ha1, _hp10, _hl1, hdBeta⟩
        omega
    · rcases h15 with ⟨_hv15, _hq5, _hp, _hl, hdValue⟩
      omega
    · rcases h16 with ⟨_hv16, _hq6, _hp, _hl, hdValue⟩
      omega
    · rcases h17 with ⟨_hv17, _hq7, _hp, _hl, hdValue⟩
      omega
    · simpa only [hFirstFive] using h18.1
  exact ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh,
    heZero, ha4nine, hx4two, hd4, hdh5,
    hf13Bound, hX, hAlphaZero, hBetaZero, hGammaF, hq15Fifth, hp14Fifth,
    ha17Fifth, hr16Low6, hq15Low6, hp14Low6, ha17Low6,
    hdFifth, hdLow6, hdHigh6,
    dep_p, dep_e, dep_f, dep_hp, dep_hpa, dep_hW12, dep_hk18, dep_hpNG, dep_hpWidth, dep_hpd, dep_hpHead, dep_hpLow, dep_hpHigh, dep_he, dep_hf, dep_hp4, dep_hpLow5, dep_hpHigh5, dep_hOldCases, dep_heZero, dep_hfOne, dep_hdNine, dep_q, dep_v, dep_V, dep_a, dep_b, dep_c, dep_h, dep_hW8, dep_hk9, dep_hqcanActual, dep_hvcanActual, dep_hqAdm, dep_hvAdm, dep_hVQ, dep_hQL, dep_hvQ, dep_hqp, dep_hvq, dep_hclock, dep_hqHead, dep_hqLow, dep_hqHigh, dep_ha, dep_hb, dep_hc, dep_hh, dep_hvHead, dep_hvLow, dep_hvHigh, dep_hW9, dep_hk11, dep_hq4, dep_hv3, dep_hv4, dep_hvLow4, dep_hvLow5, dep_hvHigh4, dep_hvHigh5, dep_hqLow5, dep_hFifthTarget, dep_hW12Again, dep_hk17, dep_hQHigh5Zero, dep_hpExactNine, dep_hpLow5Zero, dep_i, dep_hi5, dep_hiV, dep_hiNine, dep_hState, dep_hEarlier, dep_hProfile, dep_hiRoom, dep_hiBeforeMiddle, hFirstFive, hOldestEighteen⟩

#print axioms original88_retained_donor_sixth_departure_of_first_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture
