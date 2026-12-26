import P196.Actual196AZeroTagZeroSecondReturnFinite
import P196.Actual196AZeroTagTwoSmallReturnActual

/-!
# The actual tag0 second gap is impossible

The existing ten-row machine follows the same canonical predecessors.
The return at column5 is followed by the actual column6, whose value
is unrestricted except for the universal coefficient bound. Its two
finite carry frames have no possible continuation.

The final statement retains the original four A0 rows, all row links,
the joined nine-row witnesses and the two remaining positive gaps.
No strict compilation or orbit-wide conclusion is asserted here.
-/

namespace Actual196AZeroTagZeroSecondReturnActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierClock Actual196AZeroEarlierInverse
open Actual196AZeroTaggedClock Actual196AZeroTenClockGapBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The following physical column is not fixed to any particular value. -/
theorem ten_rows_no_second_gap (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r) (hL : 10 ≤ L)
    (hnines : ∀ i, 1 ≤ i → i ≤ 4 → p i = 9)
    (htail : p 5 = 16) : False := by
  have hp6 : p 6 ≤ 18 := by
    have hs : columnSum (output v1) L 6 = p 6 := by
      simpa only [nextColumns,h.nine.base.c1,if_pos] using
        h.nine.base.v1p 6 (by omega)
    rw [← hs]
    exact columnSum_bounded (output v1) L
      (fun i _hi => output_bounded v1 i) 6 (by omega)
  let wanted : Fin 19 := ⟨p 6,by omega⟩
  apply Actual196AZeroTagZeroSecondReturnFinite.no_sixth_step wanted
    (fun n => Actual196AZeroTenClockGapBound.physicalFrame
      L (n+1) v1 v2 v3 v4 u w z y x r)
  · exact ten_physical_initial L p v1 v2 v3 v4 u w z y x r h
  · intro n hn
    exact ten_physical_next 9 L (n+1) p v1 v2 v3 v4 u w z y x r h
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · exact ten_physical_next 16 L 5 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) htail
  · exact ten_physical_next wanted.val L 6 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) rfl

/-- The tenth row is the genuine predecessor of the retained ninth row. -/
theorem joined_tag_zero_no_second_gap (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hwide : 11 ≤ L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i ≤ 4 → columnSum d L i = 9)
    (htail : columnSum d L 5 = 16) : False := by
  have rows := Actual196AZeroTaggedClock.joined_rows t L 0
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hhead
  have hthree := hjoined.2
  obtain ⟨_hj,_he7,_he8,he9,_hc7,_hp7,_hsecond,_hc8,_hp8,_hc9,hp9,
    _hs7,_hs8,_hs9⟩ := hthree
  have h8 : eighthGrowth 0 = 0 := rfl
  have h9 : ninthGrowth 0 = 0 := rfl
  simp only [h8,h9,Nat.sub_zero] at he9 hp9
  obtain ⟨e10,K,he10,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-6-3) (L-2) e9 (by omega) he9
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  let z := columnSum e7 (L-2)
  let y := columnSum e8 (L-2)
  let x := columnSum e9 (L-2)
  let r := columnSum e10 K
  change nextWidth r K = L-2 at hW
  change (∀ i, i < L-2 → nextColumns r K i = x i) at hcols
  have ha : Admissible K r := canonical_admissible _ _ _ he10
  have hp0 : nextColumns r K 0 = 1 :=
    (hcols 0 (by omega)).trans hp9.1
  obtain ⟨hc,hr0⟩ := outer_one_overflow_ten r K ha hp0
  have hKL : K = L-3 := by
    have hw := hW
    simp only [nextWidth,hc,Nat.one_ne_zero,if_false] at hw
    omega
  subst K
  have hten : TenRows L p v1 v2 v3 v4 u w z y x r :=
    ⟨rows,ha,hc,hr0,hcols⟩
  exact ten_rows_no_second_gap L p v1 v2 v3 v4 u w z y x r
    hten (by omega) hnines htail

/-- The same actual A0 witnesses remain, with gap2 removed. -/
theorem actual_A0_gap_one_or_three (t L m : Nat) (d : Nat → Nat)
    (ht : 126 ≤ t) (hm : 1 ≤ m) (hwide : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m 0) :
    ∃ e f g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f (L - 1) ∧
      Canonical (orbit 196 (t - 3)) g (L - 1) ∧
      Canonical (orbit 196 (t - 4)) h (L - 2) ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
      DecimalDigits.carry (columnSum g (L - 1)) (L - 1) = 0 ∧
      DecimalDigits.carry (columnSum h (L - 2)) (L - 2) = 1 ∧
      wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
      wordPrefix (columnSum f (L - 1)) (m + 5) =
        Actual196AZeroNineRun.middleRow m 14 14 ∧
      columnSum h (L - 2) 0 = 16 ∧
      (∀ i, 1 ≤ i → i < m + 3 →
        columnSum h (L - 2) i = 9 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (i + 1) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - i) = 1 ∧
        DecimalDigits.carry (columnSum h (L - 2)) (L - 2 - 1 - i) = 1) ∧
      columnSum h (L - 2) (m + 3) = 16 ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      (∀ i, i < L →
        nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum g (L - 1)) (L - 1) i = columnSum f (L - 1) i) ∧
      (∀ i, i < L - 1 →
        nextColumns (columnSum h (L - 2)) (L - 2) i = columnSum g (L - 1) i) ∧
      ∃ j : Nat, ∃ e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat,
        Actual196AZeroTaggedClock.JoinedNine (t-4) (L-2) j h e1 e2 e3 e4 e5 e6 e7 e8 e9 ∧
        (j=0 ∨ (j=2 ∧ m=1)) ∧ (m=1 ∨ m=3) := by
  obtain ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,hm3⟩ :=
    Actual196AZeroTagTwoSmallReturnActual.actual_A0_tag_two_gap_one
      t L m d ht hm hwide hcan hp
  have hmne : m ≠ 2 := by
    intro heq
    rcases htags with hz | htwo
    · subst j
      have hr : columnSum h (L-2) 5 = 16 := by
        simpa only [heq,Nat.reduceAdd] using hreturn
      exact joined_tag_zero_no_second_gap (t-4) (L-2)
        h e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined
        (by omega) (by omega) hh0
        (fun i hi hi4 => (hrun i hi (by omega)).1) hr
    · omega
  have hm13 : m = 1 ∨ m = 3 := by omega
  exact ⟨e,f,g,h,he,hf,hg,hh,hce,hcf,hcg,hch,
    hsource,hrow,hh0,hrun,hreturn,hse,hsf,hsg,hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,hm13⟩

#print axioms ten_rows_no_second_gap
#print axioms joined_tag_zero_no_second_gap
#print axioms actual_A0_gap_one_or_three
end Actual196AZeroTagZeroSecondReturnActual
