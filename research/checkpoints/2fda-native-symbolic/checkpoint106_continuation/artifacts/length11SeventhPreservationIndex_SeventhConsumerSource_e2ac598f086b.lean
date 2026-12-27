import P196.Actual196BSecondNongrowingElevenAncestrySixth
import P196.Actual196BSecondNongrowingElevenAncestrySeventhCore

/-! A third eight-step ancestry obstruction refines the existing eight-word
membership on the same retained canonical row. The inherited time and width
bounds suffice; no extra hypothesis or predecessor selection is introduced.
Independent source review and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenAncestrySeventh

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestrySixth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def sevenWords : List (List Nat) :=
  eightWords.filter (fun w => decide (w≠seventhExcludedWord))

theorem seven_word_count :
    sevenWords.length=7 ∧ sevenWords.Nodup ∧
      sevenWords.all (fun w => decide (w.length=11))=true := by
  decide +kernel

/-- Refine the supplied membership without replacing its canonical row. -/
theorem actual_seven_word_membership
    (t L : Nat) (d : Nat → Nat)
    (ht : 8≤t) (hL : 19≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hmem : wordPrefix (columnSum d L) 11∈eightWords) :
    wordPrefix (columnSum d L) 11∈sevenWords := by
  have hne : wordPrefix (columnSum d L) 11≠seventhExcludedWord := by
    intro hp
    exact actual_seventh_eleven_word_impossible t L d ht hL hd hp
  unfold sevenWords
  exact List.mem_filter.mpr ⟨hmem,decide_eq_true hne⟩

/-- Keep the same oldest actual row and reduce its family to seven words. -/
theorem actual_B11_gap_four_oldest_seven_words
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 11∈sevenWords := by
  obtain ⟨y,Y,hy,hwidth,hmem⟩ :=
    actual_B11_gap_four_oldest_eight_words t L d ht hd hc hpal hp
  have hY : 27≤Y :=
    Actual196BSecondNongrowingDeeperInverse.oldest_width_lower t Y y ht hy
  exact ⟨y,Y,hy,hwidth,
    actual_seven_word_membership (t-13) Y y
      (by omega) (by omega) hy hmem⟩

#print axioms seven_word_count
#print axioms actual_seven_word_membership
#print axioms actual_B11_gap_four_oldest_seven_words

end Actual196BSecondNongrowingElevenAncestrySeventh
