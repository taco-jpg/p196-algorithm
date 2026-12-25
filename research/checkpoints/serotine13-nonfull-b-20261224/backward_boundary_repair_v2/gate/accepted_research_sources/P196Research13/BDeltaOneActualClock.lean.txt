import DeltaOneTripleOverflowActual
import P196.Direct196Overflow.BFifthActual
import P196.Direct196Overflow.ZeroGapBThirdActual

/-! Pending consumer of the new six-row finite certificate.  Every row below
is the canonical word at its stated ordinary196 time.  At the sharp nonfull
B width, a palindrome-producing target forces the extra incoming step to be
nongrowth.  This does not exclude that surviving clock or decide P196. -/
namespace P196Research13.BDeltaOneActualClock

open Direct196Overflow
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem same_canonical_successor_columns
    (t K L : Nat) (e d : Nat → Nat)
    (he : Canonical (orbit 196 t) e K)
    (hd : Canonical (orbit 196 (t + 1)) d L) :
    ∀ i, i < L →
      nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 t) e (columnSum e K) K he (fun _ _ => rfl)
  change Canonical (orbit 196 (t + 1)) f
    (nextWidth (columnSum e K) K) at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hd
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

/-- A late B target of width2m+9 producing an overflowing palindrome has a
canonical sixth predecessor of the SAME width as its fifth predecessor.
The five already accepted carries are1,1,0,0,0; the new preceding carry is0.
No independent completion, arbitrary inverse, or different seed is used. -/
theorem actual_delta_one_sixth_predecessor_nongrowth
    (t m : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) =
      ZeroGapB.target m 11)
    (hc : DecimalDigits.carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 6)) e (2 * m + 7) ∧
      DecimalDigits.carry (columnSum e (2 * m + 7)) (2 * m + 7) = 0 := by
  obtain ⟨_,e1,e2,e3,he1,he2,he3,hc1,hc2,hc3,_,_,hp3,_⟩ :=
    ZeroGapBThirdActual.previous_three_B_prefixes t (2 * m + 9) m 11 d
      (by omega) (by omega) hcan (Or.inr rfl) (by omega) hp
  obtain ⟨e4,he4,_,hc4,hp4,_,_,_,hcols4⟩ :=
    BFourthActual.previous_one_eight_seventeen (t - 3) (2 * m + 9) e3
      (by omega) (by omega) he3 hp3
  rw [show (t - 3) - 1 = t - 4 by omega] at he4
  obtain ⟨e5,he5,_,hc5,_,_,hcols5⟩ :=
    BFifthActual.late_previous_ten_seven_nine
      (t - 4) (2 * m + 9 - 1) e4
      (by omega) (by omega) he4 hp4
  rw [show (t - 4) - 1 = t - 5 by omega] at he5
  have hw4 : 2 * m + 9 - 1 = 2 * m + 8 := by omega
  have hw5 : (2 * m + 9 - 1) - 1 = 2 * m + 7 := by omega
  rw [hw5] at he5 hc5 hcols5
  rw [hw4] at he4 hc4 hcols4 hcols5
  obtain ⟨e6,K,he6,hW6,hcols6⟩ :=
    ZeroGapASecondActual.previous_columns (t - 5) (2 * m + 7) e5
      (by omega) he5
  rw [show (t - 5) - 1 = t - 6 by omega] at he6
  have ha6 := canonical_admissible _ _ _ he6
  by_cases hc6 : DecimalDigits.carry (columnSum e6 K) K = 0
  · have hK : K = 2 * m + 7 := by
      simpa only [nextWidth,hc6,if_true] using hW6
    subst K
    exact ⟨e6,he6,hc6⟩
  · have hbit := DecimalDigits.carry_bounded (columnSum e6 K) K
      ha6.2.2.1 K (Nat.le_refl K)
    have hc6one : DecimalDigits.carry (columnSum e6 K) K = 1 := by omega
    have hK : K = 2 * m + 6 := by
      have h := hW6
      simp only [nextWidth,hc6one,Nat.one_ne_zero,if_false] at h
      omega
    subst K
    have hcols1 := same_canonical_successor_columns (t - 1)
      (2 * m + 9) (2 * m + 9) e1 d he1
      (by simpa only [show t - 1 + 1 = t by omega] using hcan)
    have hcols2 := same_canonical_successor_columns (t - 2)
      (2 * m + 9) (2 * m + 9) e2 e1 he2
      (by simpa only [show t - 2 + 1 = t - 1 by omega] using he1)
    have hcols3 := same_canonical_successor_columns (t - 3)
      (2 * m + 9) (2 * m + 9) e3 e2 he3
      (by simpa only [show t - 3 + 1 = t - 2 by omega] using he2)
    let rows : Nat → Nat → Nat
      | 0 => columnSum e6 (2 * m + 6)
      | 1 => columnSum e5 (2 * m + 7)
      | 2 => columnSum e4 (2 * m + 8)
      | 3 => columnSum e3 (2 * m + 9)
      | 4 => columnSum e2 (2 * m + 9)
      | 5 => columnSum e1 (2 * m + 9)
      | 6 => columnSum d (2 * m + 9)
      | _ => fun _ => 0
    have hw0 : DeltaOneTripleOverflow.width (m + 3) 0 = 2 * m + 6 := by
      change 2 * (m + 3) + 0 = 2 * m + 6
      omega
    have hw1 : DeltaOneTripleOverflow.width (m + 3) 1 = 2 * m + 7 := by
      change 2 * (m + 3) + 1 = 2 * m + 7
      omega
    have hw2 : DeltaOneTripleOverflow.width (m + 3) 2 = 2 * m + 8 := by
      change 2 * (m + 3) + 2 = 2 * m + 8
      omega
    have hw3 : DeltaOneTripleOverflow.width (m + 3) 3 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hw4' : DeltaOneTripleOverflow.width (m + 3) 4 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hw5' : DeltaOneTripleOverflow.width (m + 3) 5 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hw6 : DeltaOneTripleOverflow.width (m + 3) 6 = 2 * m + 9 := by
      change 2 * (m + 3) + 3 = 2 * m + 9
      omega
    have hrows : ∀ j, j < 6 →
        Admissible (DeltaOneTripleOverflow.width (m + 3) j) (rows j) := by
      intro j hj
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [rows,hw0] using canonical_admissible _ _ _ he6
      · simpa only [rows,hw1] using canonical_admissible _ _ _ he5
      · simpa only [rows,hw2] using canonical_admissible _ _ _ he4
      · simpa only [rows,hw3] using canonical_admissible _ _ _ he3
      · simpa only [rows,hw4'] using canonical_admissible _ _ _ he2
      · simpa only [rows,hw5'] using canonical_admissible _ _ _ he1
    have hclock : ∀ j, j < 6 →
        DecimalDigits.carry (rows j) (DeltaOneTripleOverflow.width (m + 3) j) =
          if j < 3 then 1 else 0 := by
      intro j hj
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [rows,hw0,if_pos (by decide : 0 < 3)] using hc6one
      · simpa only [rows,hw1,if_pos (by decide : 1 < 3)] using hc5
      · simpa only [rows,hw2,if_pos (by decide : 2 < 3)] using hc4
      · simpa only [rows,hw3,if_neg (by decide : ¬ 3 < 3)] using hc3
      · simpa only [rows,hw4',if_neg (by decide : ¬ 4 < 3)] using hc2
      · simpa only [rows,hw5',if_neg (by decide : ¬ 5 < 3)] using hc1
    have hnext : ∀ j, j < 6 → ∀ i,
        i < DeltaOneTripleOverflow.width (m + 3) (j + 1) →
        nextColumns (rows j) (DeltaOneTripleOverflow.width (m + 3) j) i =
          rows (j + 1) i := by
      intro j hj
      have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [rows,Nat.reduceAdd,hw0,hw1] using hcols6
      · simpa only [rows,Nat.reduceAdd,hw1,hw2] using hcols5
      · simpa only [rows,Nat.reduceAdd,hw2,hw3] using hcols4
      · simpa only [rows,Nat.reduceAdd,hw3,hw4'] using hcols3
      · simpa only [rows,Nat.reduceAdd,hw4',hw5'] using hcols2
      · simpa only [rows,Nat.reduceAdd,hw5',hw6] using hcols1
    have hwidth : 2 * (m + 4) + 1 = 2 * m + 9 := by omega
    have hfalse := DeltaOneTripleOverflow.canonical_palindrome_six_step_impossible
      m rows hm hrows hclock hnext hp (orbit 196 t) d
      (by simpa only [hwidth] using hcan)
      (by intro i hi; simp only [rows,hwidth])
      (by simpa only [hwidth] using hc) hpal
    exact False.elim hfalse

#print axioms actual_delta_one_sixth_predecessor_nongrowth

end P196Research13.BDeltaOneActualClock
