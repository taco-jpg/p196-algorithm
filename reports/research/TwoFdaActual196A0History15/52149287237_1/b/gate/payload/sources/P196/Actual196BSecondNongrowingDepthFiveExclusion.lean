import P196.Actual196BSecondNongrowingNineInverse
import P196.Actual196BSecondNongrowingCaseZeroInverse
import P196.Actual196BSecondNongrowingDeeperInverse

/-!
# The complete depth-five obstruction for four retained histories

The union contains the existing 450 prefixes, the separate 62 case-zero
prefixes, and the 884 additional prefixes. Every use below retains the
same supplied canonical row. The 204 surviving prefixes are not excluded.
The late endpoint specializes an accepted width estimate at time t-13;
it does not require a new orbit computation or a first-hit premise.
Independent review and strict compilation remain pending.
-/
namespace Actual196BSecondNongrowingDepthFiveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def excludedWords : List (List Nat) :=
  Actual196BSecondNongrowingNineInverse.badWords ++
  Actual196BSecondNongrowingCaseZeroInverse.badWords ++
  Actual196BSecondNongrowingDeeperInverse.additionalBadWords

theorem excluded_word_count : excludedWords.length=1396 := by
  decide +kernel

theorem actual_excluded_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 5≤t) (hL : 14≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hbad : wordPrefix (columnSum d L) 9∈excludedWords) : False := by
  simp only [excludedWords,List.mem_append] at hbad
  rcases hbad with h450 | h62 | h884
  · exact Actual196BSecondNongrowingNineInverse.actual_bad_nine_impossible
      t L d (by omega) (by omega) hd h450
  · exact Actual196BSecondNongrowingCaseZeroInverse.actual_bad_nine_impossible
      t L d (by omega) (by omega) hd h62
  · exact Actual196BSecondNongrowingDeeperInverse.actual_additional_bad_nine_impossible
      t L d ht hL hd h884

theorem late_oldest_excluded_nine_impossible
    (t K : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 (t-13)) d K)
    (hbad : wordPrefix (columnSum d K) 9∈excludedWords) : False := by
  have hK :=
    Actual196BSecondNongrowingDeeperInverse.oldest_width_lower t K d ht hd
  exact actual_excluded_nine_impossible (t-13) K d
    (by omega) (by omega) hd hbad

#print axioms actual_excluded_nine_impossible
#print axioms late_oldest_excluded_nine_impossible

end Actual196BSecondNongrowingDepthFiveExclusion
