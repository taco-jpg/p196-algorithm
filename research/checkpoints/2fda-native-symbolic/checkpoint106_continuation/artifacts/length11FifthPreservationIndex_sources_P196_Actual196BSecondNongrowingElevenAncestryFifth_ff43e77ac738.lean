import P196.Actual196BSecondNongrowingElevenAncestryFourth
import P196.Actual196BSecondNongrowingElevenAncestryFifthCore

/-! An eight-step ancestry obstruction refines the existing ten-word
membership on the same retained canonical row. The inherited time and width
bounds suffice; no extra hypothesis or predecessor selection is introduced.
Independent source review and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenAncestryFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestryFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def nineWords : List (List Nat) :=
  tenWords.filter (fun w => decide (w≠fifthExcludedWord))

theorem nine_word_count :
    nineWords.length=9 ∧ nineWords.Nodup ∧
      nineWords.all (fun w => decide (w.length=11))=true := by
  decide +kernel

/-- Refine the supplied membership without replacing its canonical row. -/
theorem actual_nine_word_membership
    (t L : Nat) (d : Nat → Nat)
    (ht : 8≤t) (hL : 19≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hmem : wordPrefix (columnSum d L) 11∈tenWords) :
    wordPrefix (columnSum d L) 11∈nineWords := by
  have hne : wordPrefix (columnSum d L) 11≠fifthExcludedWord := by
    intro hp
    exact actual_fifth_eleven_word_impossible t L d ht hL hd hp
  unfold nineWords
  exact List.mem_filter.mpr ⟨hmem,decide_eq_true hne⟩

/-- Keep the same oldest actual row and reduce its family to nine words. -/
theorem actual_B11_gap_four_oldest_nine_words
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 11∈nineWords := by
  obtain ⟨y,Y,hy,hwidth,hmem⟩ :=
    actual_B11_gap_four_oldest_ten_words t L d ht hd hc hpal hp
  have hY : 27≤Y :=
    Actual196BSecondNongrowingDeeperInverse.oldest_width_lower t Y y ht hy
  exact ⟨y,Y,hy,hwidth,
    actual_nine_word_membership (t-13) Y y
      (by omega) (by omega) hy hmem⟩

#print axioms nine_word_count
#print axioms actual_nine_word_membership
#print axioms actual_B11_gap_four_oldest_nine_words

end Actual196BSecondNongrowingElevenAncestryFifth
