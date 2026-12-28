import P196.Direct196Overflow.ALatePrefixExclusion
import P196.Direct196Overflow.ZeroGapAFirstHit

/-!
The complete A0 classification is combined with the existing actual
[14,14,9] exclusion. The surviving second predecessor is the same
canonical zero-filled row supplied by that classification and is already
palindromic. No next-palindrome or first-hit premise is used by the main
endpoint. All finite and predecessor classifications are imported.
-/

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
  NormalizationBridge SevenColumnProjection Direct196Overflow

namespace Actual196AZeroFullEarlierPalindrome

private theorem nine_prefix_three (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) = ZeroGapAFull.nineFourteen m) :
    wordPrefix q 3 = [14,14,9] := by
  have htake := congrArg (fun w : List Nat => w.take 3) hp
  have hk : 3 ≤ m + 5 := by omega
  have hprojection :
      (wordPrefix q (m + 5)).take 3 = wordPrefix q 3 := by
    simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
      Nat.min_eq_left hk]
  change (wordPrefix q (m + 5)).take 3 =
    (ZeroGapAFull.nineFourteen m).take 3 at htake
  rw [hprojection] at htake
  simpa [ZeroGapAFull.nineFourteen, List.replicate_succ] using htake

/-- Every late complete positive-gap A0 row has a palindromic actual
second predecessor, with the exact canonical word and preceding value. -/
theorem actual_full_A0_zero_predecessor
    (t m : Nat) (d : Nat → Nat) (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) =
      ZeroGapA.target m 0) :
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 2)) f (m + 5) ∧
      DecimalDigits.carry (columnSum f (m + 5)) (m + 5) = 1 ∧
      wordPrefix (columnSum f (m + 5)) (m + 5) =
        ZeroGapAFull.zeroFourteen m ∧
      Palindrome (orbit 196 (t - 2)) ∧
      orbit 196 (t - 1) = 154 * (10 ^ (m + 3) + 1) := by
  obtain ⟨f,hf,hcarry,hcases⟩ :=
    ZeroGapAFull.actual196_full_previous_values t m d (by omega) hm hcan hp
  rcases hcases with ⟨hzero,hvalue⟩ | ⟨_hodd,hnine,_hvalue⟩
  · exact ⟨f,hf,hcarry,hzero,
      ZeroGapAFirstHit.zeroFourteen_actual_palindrome (t - 2) m f
        (by omega) hf hzero,hvalue⟩
  · exact False.elim
      (ALatePrefixExclusion.actual_14149_impossible (t - 2) (m + 5) f
        (by omega) hf (nine_prefix_three _ m hnine))

/-- The complete-A first-hit exclusion extends to every positive gap.
The explicit no-earlier-palindrome premise is retained. -/
theorem first_hit_full_A0_positive_gap_impossible
    (t m : Nat) (d : Nat → Nat) (ht : 104 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) =
      ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) : False := by
  obtain ⟨_f,_hf,_hc,_hword,hpal,_hvalue⟩ :=
    actual_full_A0_zero_predecessor t m d ht hm hcan hp
  exact (hfirst (t - 2) (by omega)) hpal

end Actual196AZeroFullEarlierPalindrome

#print axioms Actual196AZeroFullEarlierPalindrome.actual_full_A0_zero_predecessor
#print axioms Actual196AZeroFullEarlierPalindrome.first_hit_full_A0_positive_gap_impossible
