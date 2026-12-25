import P196Research13.BDeltaOneEighthClock
import P196Research13.BDeltaOneNinthProfiles

/-! SOURCE-ONLY actual196 consumer of the fixed ninth-prefix classification.
The SAME seventh history, eighth predecessor, and both full successor joins
are retained. Both surviving ninth prefixes remain; this module asserts
no nine-row obstruction and no realization of either prefix on196. -/
namespace P196Research13.BDeltaOneNinthClock

open Direct196Overflow
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem prefix_three_congr (q r : Nat → Nat) (L : Nat)
    (hL : 3 ≤ L) (h : ∀ i, i < L → q i = r i) :
    wordPrefix q 3 = wordPrefix r 3 := by
  have he := Agent124.PrefixK.projectK_congr 3 q r L h
  simpa only [Agent124.PrefixK.projectK_long 3 q L hL,
    Agent124.PrefixK.projectK_long 3 r L hL] using he

/-- The ninth original predecessor must overflow into the SAME nongrowth
eighth row. Its width is exactly2m+6, and the two surviving old-guard prefix
alternatives are retained at the actual source time t-9. -/
theorem actual_delta_one_ninth_history
    (t m : Nat) (d : Nat → Nat)
    (ht : 109 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) =
      ZeroGapB.target m 11)
    (hc : DecimalDigits.carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ∃ h : BDeltaOneEarlierClock.SevenHistory t m,
      ∃ e8 e9 : Nat → Nat,
        Canonical (orbit 196 (t - 8)) e8 (2 * m + 7) ∧
        DecimalDigits.carry (columnSum e8 (2 * m + 7)) (2 * m + 7) = 0 ∧
        (wordPrefix (columnSum e8 (2 * m + 7)) 3 = [1,4,12] ∨
         wordPrefix (columnSum e8 (2 * m + 7)) 3 = [1,4,13]) ∧
        (∀ i, i < 2 * m + 7 →
          nextColumns (columnSum e8 (2 * m + 7)) (2 * m + 7) i =
            columnSum h.seventh (2 * m + 7) i) ∧
        Canonical (orbit 196 (t - 9)) e9 (2 * m + 6) ∧
        DecimalDigits.carry (columnSum e9 (2 * m + 6)) (2 * m + 6) = 1 ∧
        (wordPrefix (columnSum e9 (2 * m + 6)) 3 = [10,3,9] ∨
         wordPrefix (columnSum e9 (2 * m + 6)) 3 = [10,12,18]) ∧
        ∀ i, i < 2 * m + 7 →
          nextColumns (columnSum e9 (2 * m + 6)) (2 * m + 6) i =
            columnSum e8 (2 * m + 7) i := by
  obtain ⟨h,e8,he8,hc8,hp8,hcols8⟩ :=
    BDeltaOneEighthClock.actual_delta_one_eighth_predecessor_nongrowth
      t m d (by omega) hm hcan hp hc hpal
  obtain ⟨e9,K,he9,hW9,hcols9⟩ :=
    ZeroGapASecondActual.previous_columns (t - 8) (2 * m + 7) e8
      (by omega) he8
  rw [show (t - 8) - 1 = t - 9 by omega] at he9
  have hprefix9 := prefix_three_congr
    (nextColumns (columnSum e9 K) K) (columnSum e8 (2 * m + 7))
    (2 * m + 7) (by omega) hcols9
  have himage9 := hp8
  rw [← hprefix9] at himage9
  obtain ⟨hc9,hp9⟩ := BDeltaOneNinthProfiles.actual_one_four_source
    (t - 9) K e9 (by omega) he9 himage9
  have hwidth : K = 2 * m + 6 := by
    simp only [nextWidth,hc9,Nat.one_ne_zero,if_false] at hW9
    omega
  subst K
  exact ⟨h,e8,e9,he8,hc8,hp8,hcols8,he9,hc9,hp9,hcols9⟩

#print axioms actual_delta_one_ninth_history

end P196Research13.BDeltaOneNinthClock
