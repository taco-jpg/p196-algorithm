import P196.Actual196BSecondNongrowingElevenAncestrySeventh
import P196.Actual196BSecondNongrowingElevenRootSixBoundaryCore

/-! Preserve the existing seven-word family on the same canonical row y.
If that same row has original word index6, its fifth older actual row has
the exact retained boundary prefix. The boundary and its640 growing
predecessor alternatives remain unresolved. No original family member
is removed by this necessary ancestry condition. Independent source
review and strict compilation remain pending. -/
namespace Actual196BSecondNongrowingElevenRootSixBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingElevenAncestrySeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Keep the same y and, in original branch6, its actual fifth older row. -/
theorem actual_B11_gap_four_root_six_boundary
    (t L : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L=1)
    (hpal : Palindrome (step (orbit 196 t)))
    (hp : wordPrefix (columnSum d L) 8=ZeroGapB.target 4 11) :
    ∃ y Y, Canonical (orbit 196 (t-13)) y Y ∧ Y+4=L ∧
      wordPrefix (columnSum y Y) 11∈sevenWords ∧
      (wordPrefix (columnSum y Y) 11=rootSixWord →
        ∃ z Z, Canonical (orbit 196 (t-18)) z Z ∧ Y≤Z+5 ∧
          wordPrefix (columnSum z Z) 11=fifthBoundaryWord) := by
  obtain ⟨y,Y,hy,hwidth,hmem⟩ :=
    actual_B11_gap_four_oldest_seven_words t L d ht hd hc hpal hp
  have hY : 27≤Y :=
    Actual196BSecondNongrowingDeeperInverse.oldest_width_lower t Y y ht hy
  have hancestor : wordPrefix (columnSum y Y) 11=rootSixWord →
      ∃ z Z, Canonical (orbit 196 (t-18)) z Z ∧ Y≤Z+5 ∧
        wordPrefix (columnSum z Z) 11=fifthBoundaryWord := by
    intro hroot
    obtain ⟨z,Z,hz,hYZ,hz_prefix⟩ :=
      actual_root_six_fifth_ancestor (t-13) Y y
        (by omega) (by omega) hy hroot
    have htime : (t-13)-5=t-18 := by omega
    rw [htime] at hz
    exact ⟨z,Z,hz,hYZ,hz_prefix⟩
  exact ⟨y,Y,hy,hwidth,hmem,hancestor⟩

#print axioms actual_B11_gap_four_root_six_boundary

end Actual196BSecondNongrowingElevenRootSixBoundary
