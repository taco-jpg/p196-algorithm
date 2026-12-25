import P196Research13.BDeltaOneEarlierClock
import P196Research13.BEightPrefixActual

/-! SOURCE-ONLY preparation for the exact actual196 consumer of the separate
eight-row certificate. The physical certificate remains owned by its adapter.
The original sixth-predecessor source and previous frozen consumers are unchanged. -/
namespace P196Research13.BDeltaOneEighthClock

open Direct196Overflow
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem canonical_successor_columns (u K L : Nat) (e d : Nat → Nat)
    (he : Canonical (orbit 196 u) e K)
    (hd : Canonical (orbit 196 (u + 1)) d L) :
    ∀ i, i < L →
      nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 u) e (columnSum e K) K he (fun _ _ => rfl)
  change Canonical (orbit 196 (u + 1)) f
    (nextWidth (columnSum e K) K) at hnext
  obtain ⟨hW,hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hnext hd
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

/-- Each row is the complete column-sum word of the designated original
canonical predecessor. Only indices0 through8 will enter the certificate. -/
private def physicalRows (t m : Nat) (h : BDeltaOneEarlierClock.SevenHistory t m)
    (e8 e4 e3 e2 e1 d : Nat → Nat) : Nat → Nat → Nat
  | 0 => columnSum e8 (2 * m + 6)
  | 1 => columnSum h.seventh (2 * m + 7)
  | 2 => columnSum h.sixth (2 * m + 7)
  | 3 => columnSum h.fifth (2 * m + 7)
  | 4 => columnSum e4 (2 * m + 8)
  | 5 => columnSum e3 (2 * m + 9)
  | 6 => columnSum e2 (2 * m + 9)
  | 7 => columnSum e1 (2 * m + 9)
  | 8 => columnSum d (2 * m + 9)
  | _ => fun _ => 0

/-- The eighth incoming row on the SAME ordinary196 history is nongrowth.
The only remaining local overflow profile is eliminated by the separate
eight-row certificate, with every complete canonical row and join retained. -/
theorem actual_delta_one_eighth_predecessor_nongrowth
    (t m : Nat) (d : Nat → Nat)
    (ht : 108 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) =
      ZeroGapB.target m 11)
    (hc : DecimalDigits.carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ∃ h : BDeltaOneEarlierClock.SevenHistory t m, ∃ e8 : Nat → Nat,
      Canonical (orbit 196 (t - 8)) e8 (2 * m + 7) ∧
      DecimalDigits.carry (columnSum e8 (2 * m + 7)) (2 * m + 7) = 0 ∧
      (wordPrefix (columnSum e8 (2 * m + 7)) 3 = [1,4,12] ∨
       wordPrefix (columnSum e8 (2 * m + 7)) 3 = [1,4,13]) ∧
      ∀ i, i < 2 * m + 7 →
        nextColumns (columnSum e8 (2 * m + 7)) (2 * m + 7) i =
          columnSum h.seventh (2 * m + 7) i := by
  obtain ⟨h,hcases⟩ := BDeltaOneEarlierClock.actual_delta_one_eighth_history
    t m d ht hm hcan hp hc hpal
  rcases hcases with hzero | hgrowth
  · exact ⟨h,hzero⟩
  · obtain ⟨e8,he8,hc8,hp8,hcols8⟩ := hgrowth
    obtain ⟨_,e1,e2,e3,he1,he2,he3,hc1,hc2,hc3,_,_,hp3,_⟩ :=
      ZeroGapBThirdActual.previous_three_B_prefixes t (2 * m + 9) m 11 d
        (by omega) (by omega) hcan (Or.inr rfl) (by omega) hp
    obtain ⟨e4,he4,_,hc4,_,_,_,_,hcols4⟩ :=
      BFourthActual.previous_one_eight_seventeen (t - 3) (2 * m + 9) e3
        (by omega) (by omega) he3 hp3
    rw [show (t - 3) - 1 = t - 4 by omega] at he4
    have hwidth4 : 2 * m + 9 - 1 = 2 * m + 8 := by omega
    rw [hwidth4] at he4 hc4 hcols4
    have hcols5 := canonical_successor_columns (t - 5)
      (2 * m + 7) (2 * m + 8) h.fifth e4 h.canonical_fifth
      (by simpa only [show t - 5 + 1 = t - 4 by omega] using he4)
    have hcols3 := canonical_successor_columns (t - 3)
      (2 * m + 9) (2 * m + 9) e3 e2 he3
      (by simpa only [show t - 3 + 1 = t - 2 by omega] using he2)
    have hcols2 := canonical_successor_columns (t - 2)
      (2 * m + 9) (2 * m + 9) e2 e1 he2
      (by simpa only [show t - 2 + 1 = t - 1 by omega] using he1)
    have hcols1 := canonical_successor_columns (t - 1)
      (2 * m + 9) (2 * m + 9) e1 d he1
      (by simpa only [show t - 1 + 1 = t by omega] using hcan)
    let rows : Nat → Nat → Nat := physicalRows t m h e8 e4 e3 e2 e1 d
    have hw0 : BEightPrefix.width8 (m + 3) 0 = 2 * m + 6 := by
      change 2 * (m + 3) + 0 = 2 * m + 6
      omega
    have hw1 : BEightPrefix.width8 (m + 3) 1 = 2 * m + 7 := by
      change 2 * (m + 3) + 1 = 2 * m + 7
      omega
    have hw2 : BEightPrefix.width8 (m + 3) 2 = 2 * m + 7 := by
      change 2 * (m + 3) + 1 = 2 * m + 7
      omega
    have hw3 : BEightPrefix.width8 (m + 3) 3 = 2 * m + 7 := by
      change 2 * (m + 3) + 1 = 2 * m + 7
      omega
    have hw4 : BEightPrefix.width8 (m + 3) 4 = 2 * m + 8 := by
      change 2 * (m + 3) + 2 = 2 * m + 8
      omega
    have hw5 : BEightPrefix.width8 (m + 3) 5 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hw6 : BEightPrefix.width8 (m + 3) 6 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hw7 : BEightPrefix.width8 (m + 3) 7 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hw8 : BEightPrefix.width8 (m + 3) 8 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hrows : ∀ j, j < 8 →
        Admissible (BEightPrefix.width8 (m + 3) j) (rows j) := by
      intro j hj
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [rows,physicalRows,hw0] using NormalizationBridge.canonical_admissible _ _ _ he8
      · simpa only [rows,physicalRows,hw1] using
          NormalizationBridge.canonical_admissible _ _ _ h.canonical_seventh
      · simpa only [rows,physicalRows,hw2] using
          NormalizationBridge.canonical_admissible _ _ _ h.canonical_sixth
      · simpa only [rows,physicalRows,hw3] using
          NormalizationBridge.canonical_admissible _ _ _ h.canonical_fifth
      · simpa only [rows,physicalRows,hw4] using NormalizationBridge.canonical_admissible _ _ _ he4
      · simpa only [rows,physicalRows,hw5] using NormalizationBridge.canonical_admissible _ _ _ he3
      · simpa only [rows,physicalRows,hw6] using NormalizationBridge.canonical_admissible _ _ _ he2
      · simpa only [rows,physicalRows,hw7] using NormalizationBridge.canonical_admissible _ _ _ he1
    have hclock : ∀ j, j < 8 →
        DecimalDigits.carry (rows j) (BEightPrefix.width8 (m + 3) j) =
          BEightPrefix.overflow8 j := by
      intro j hj
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [rows,physicalRows,hw0,BEightPrefix.overflow8] using hc8
      · simpa [rows,physicalRows,hw1,BEightPrefix.overflow8] using h.carry_seventh
      · simpa [rows,physicalRows,hw2,BEightPrefix.overflow8] using h.carry_sixth
      · simpa [rows,physicalRows,hw3,BEightPrefix.overflow8] using h.carry_fifth
      · simpa [rows,physicalRows,hw4,BEightPrefix.overflow8] using hc4
      · simpa [rows,physicalRows,hw5,BEightPrefix.overflow8] using hc3
      · simpa [rows,physicalRows,hw6,BEightPrefix.overflow8] using hc2
      · simpa [rows,physicalRows,hw7,BEightPrefix.overflow8] using hc1
    have hnext : ∀ j, j < 8 → ∀ i,
        i < BEightPrefix.width8 (m + 3) (j + 1) →
        nextColumns (rows j) (BEightPrefix.width8 (m + 3) j) i =
          rows (j + 1) i := by
      intro j hj
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
        j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw0,hw1] using hcols8
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw1,hw2] using h.seventh_to_sixth
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw2,hw3] using h.sixth_to_fifth
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw3,hw4] using hcols5
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw4,hw5] using hcols4
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw5,hw6] using hcols3
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw6,hw7] using hcols2
      · simpa only [rows,physicalRows,Nat.reduceAdd,hw7,hw8] using hcols1
    have hsource : wordPrefix (rows 0) 3 = [11,7,0] := by
      simpa only [rows,physicalRows] using hp8
    have htarget : wordPrefix (rows 8) (m + 4) = ZeroGapB.target m 11 := by
      simpa only [rows,physicalRows] using hp
    have hwidth : 2 * (m + 4) + 1 = 2 * m + 9 := by omega
    have hfalse := BEightPrefix.canonical_eight_rows_impossible
      m rows hm hrows hclock hnext hsource htarget (orbit 196 t) d
      (by simpa only [hwidth] using hcan)
      (by intro i hi; simp only [rows,physicalRows,hwidth])
      (by simpa only [hwidth] using hc) hpal
    exact False.elim hfalse

#print axioms actual_delta_one_eighth_predecessor_nongrowth

end P196Research13.BDeltaOneEighthClock
