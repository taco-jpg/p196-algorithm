import P196Research82.Source35RetainedDonorFifth
import P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion
import P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine

/-!
SOURCE_ONLY_NATIVE_PENDING.
The exact original88 inner full18 caller is preserved. All original38 donor
facts and twelve physical fifth-transport conclusions are retained. The
original free u17c is selected only in the added conclusion's implication.
The SAME a17c supplies its actual5279 predecessor; the existing exact-nine
endpoint then forces the original e13 to zero. No original12 producer,
new age premise, canonical x13 premise or requested fifth equality is added.
The selected Source35OriginalRowIdentification source is f2aad2f5, whose
DonorNongrowingRows definition is literal. Historical babc custody is separate.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion
open P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine

set_option autoImplicit false
set_option Elab.async false

theorem original88_retained_donor_fifth_zero_of_first_bit_zero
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
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1) := by
  have hList : [columnSum x13 ((K-1)-1) 0, columnSum x13 ((K-1)-1) 1,
      columnSum x13 ((K-1)-1) 2, columnSum x13 ((K-1)-1) 3,
      columnSum x13 ((K-1)-1) 4, columnSum x13 ((K-1)-1) 5] =
      [10,4,4,12,2+9*e13,8+9*f13] := hPrefix
  have hFourth : columnSum x13 ((K-1)-1) 4 = 2+9*e13 :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj hList).2).2).2).2).1
  have hTransport := P196Research82.Source35RetainedDonorFifth.same_retained_donor_fifth
    t ((K-1)-1) e13 x13 p14c q15c r16c a17c u17c v17c w17c H17c
    (by omega) hRows he hFourth hwOne
  obtain ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5⟩ := hTransport
  have hSelected : (u17c = 0 →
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
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1) := by
    intro huZero
    have hRowsCopy := hRowsOld
    obtain ⟨_hp14, _hp14NG, _hp14Width, _hp14Head, _hp14Low, _hp14High,
      _hp14Digits, _hp14Columns,
      _hq15, _hq15NG, _hq15Width, _hq15Head, _hq15Low, _hq15High,
      _hq15Digits, _hq15Columns,
      _hr16, _hr16NG, _hr16Width, _hr16Head, _hr16Low, _hr16High,
      _hr16Digits, _hr16Columns,
      ha17, _ha17G, _ha17Width, ha17Head, _ha17Low, _ha17High,
      _ha17Digits, _ha17Columns, _huBound, hvBound, _hwBound, _hHBound,
      hwv, _hwH⟩ := hRowsCopy
    have hvOne : v17c = 1 := by omega
    have haHeadList : [columnSum a17c (((K-1)-1)-1) 0,
        columnSum a17c (((K-1)-1)-1) 1, columnSum a17c (((K-1)-1)-1) 2,
        columnSum a17c (((K-1)-1)-1) 3] = [10,4+9*u17c,6+9*v17c,9*w17c] := ha17Head
    have ha0 : columnSum a17c (((K-1)-1)-1) 0 = 10 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) haHeadList
    have ha1raw : columnSum a17c (((K-1)-1)-1) 1 = 4+9*u17c :=
      congrArg (fun xs : List Nat => xs.getD 1 0) haHeadList
    have ha2raw : columnSum a17c (((K-1)-1)-1) 2 = 6+9*v17c :=
      congrArg (fun xs : List Nat => xs.getD 2 0) haHeadList
    have ha3raw : columnSum a17c (((K-1)-1)-1) 3 = 9*w17c :=
      congrArg (fun xs : List Nat => xs.getD 3 0) haHeadList
    have ha1 : columnSum a17c (((K-1)-1)-1) 1 = 4 := by omega
    have ha2 : columnSum a17c (((K-1)-1)-1) 2 = 15 := by omega
    have ha3 : columnSum a17c (((K-1)-1)-1) 3 = 9 := by omega
    have ha4cases : columnSum a17c (((K-1)-1)-1) 4 = 9 ∨
        columnSum a17c (((K-1)-1)-1) 4 = 10 := by omega
    obtain ⟨d, hdBefore, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh⟩ :=
      actual196_ten_four_fifteen_nine_small_fifth_incoming_nine
        (t-17) a17c (((K-1)-1)-1) ha17 (by omega) ha0 ha1 ha2 ha3 ha4cases
    have hd : Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) := by
      simpa only [show t-17-1 = t-18 by omega] using hdBefore
    have hd0 : columnSum d (((K-1)-1)-1) 0 = 5 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hdPrefix
    have hd1 : columnSum d (((K-1)-1)-1) 1 = 2 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hdPrefix
    have hd2 : columnSum d (((K-1)-1)-1) 2 = 7 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hdPrefix
    have hd3 : columnSum d (((K-1)-1)-1) 3 = 9 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hdPrefix
    obtain ⟨_p, _ep, _fp, _hpCan, _hpAdm, _hW12, _hk18, _hpNG,
      _hpWidth, _hpd, _hpHead, _hpLow, _hpHigh, _hep, _hfp, _hp4,
      _hpLow5, _hpHigh5, _hCases, _he0, _hf1, hd4⟩ :=
      actual196_five_two_seven_nine_fifth_exact_nine
        (t-18) d (((K-1)-1)-1) hd (by omega) hd0 hd1 hd2 hd3
    have hdl4 : carry (columnSum d (((K-1)-1)-1)) 4 = 0 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) hdLow
    have hdh4 : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4) = 1 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) hdHigh
    have hdh5Bound : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) ≤ 1 :=
      carry_bounded (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) hdAdm.2.2.1
        ((((K-1)-1)-1)-5) (Nat.sub_le (((K-1)-1)-1) 5)
    have htransition := (folded_carry_transition
      (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 4 (by omega) hdAdm.2.2.2.1).2
    have hindex : (((K-1)-1)-1)-1-4 = (((K-1)-1)-1)-5 := by omega
    rw [hindex, hd4, hdh4] at htransition
    have hdh5 : carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 := by omega
    have ha4nine : columnSum a17c (((K-1)-1)-1) 4 = 9 := by
      have hem := folded_emission_no_overflow
        (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) 4 (by omega) hdAdm.2.2.2.1 hdNG
      rw [hda 4 (by omega), hindex, hd4, hdl4, hdh5] at hem
      exact hem
    have heZero : e13 = 0 := by omega
    have hxFourth : columnSum x13 ((K-1)-1) 4 = 2 := by omega
    exact ⟨d, hd, hdAdm, hdNG, hdWidth, hda, hdPrefix, hdLow, hdHigh,
      heZero, ha4nine, hxFourth, hd4, hdh5⟩
  exact ⟨hRowsOld, hp14Fourth, hp14Low5, hp14High5,
    hq15Fourth, hq15Low5, hq15High5, hr16Fourth, hr16Low5, hr16High5,
    ha17Fourth, ha17Low5, ha17High5, hSelected⟩

#print axioms original88_retained_donor_fifth_zero_of_first_bit_zero

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero
