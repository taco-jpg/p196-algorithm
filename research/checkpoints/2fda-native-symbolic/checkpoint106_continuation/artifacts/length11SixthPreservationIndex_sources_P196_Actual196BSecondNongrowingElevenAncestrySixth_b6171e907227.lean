import P196.Actual196BSecondNongrowingElevenAncestryFifth
import P196.Actual196BSecondNongrowingElevenAncestrySixthCore

/-! A second eight-step ancestry obstruction refines the existing nine-word
membership on the same retained canonical row. The inherited time and width
bounds suffice; no extra hypothesis or predecessor selection is introduced.
Independent source review and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenAncestrySixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestryFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def eightWords : List (List Nat) :=
  nineWords.filter (fun w => decide (w≠sixthExcludedWord))

theorem eight_word_count :
    eightWords.length=8 ∧ eightWords.Nodup ∧
      eightWords.all (fun w => decide (w.length=11))=true := by
  decide +kernel

/-- Refine the supplied membership without replacing its canonical row. -/
theorem actual_eight_word_membership
    (t L : Nat) (d : Nat → Nat)
    (ht : 8≤t) (hL : 19≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hmem : wordPrefix (columnSum d L) 11∈nineWords) :
    wordPrefix (columnSum d L) 11∈eightWords := by
  have hne : wordPrefix (columnSum d L) 11≠sixthExcludedWord := by
    intro hp
    exact actual_sixth_eleven_word_impossible t L d ht hL hd hp
  unfold eightWords
  exact List.mem_filter.mpr ⟨hmem,decide_eq_true hne⟩

/-- Keep the same oldest actual row and reduce its family to eight words. -/
theorem actual_B11_gap_four_oldest_eight_words
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 11∈eightWords := by
  obtain ⟨y,Y,hy,hwidth,hmem⟩ :=
    actual_B11_gap_four_oldest_nine_words t L d ht hd hc hpal hp
  have hY : 27≤Y :=
    Actual196BSecondNongrowingDeeperInverse.oldest_width_lower t Y y ht hy
  exact ⟨y,Y,hy,hwidth,
    actual_eight_word_membership (t-13) Y y
      (by omega) (by omega) hy hmem⟩

#print axioms eight_word_count
#print axioms actual_eight_word_membership
#print axioms actual_B11_gap_four_oldest_eight_words

end Actual196BSecondNongrowingElevenAncestrySixth
