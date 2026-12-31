import P196.Actual196EighteenFourThirteenGrowingRefinement
import P196.Actual196NineThirteenNineZeroSixthGrowing

/-! The full old predecessor tuple is retained literally. The appended frame
belongs to its SAME actual e,K; all nongrowing alternatives and conditional
history fields remain present in the original record. -/
namespace Actual196NineThirteenNineGrowingSecondBitHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthGrowing
open Actual196EighteenFourThirteenGrowingRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NineThirteenNineGrowingSecondBitHistory
    (t L v s : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 5=[4,16,14,4,7] ∨
       wordPrefix (columnSum e K) 5=[4,16,14,9,6])) ∨
     (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      s=0 ∧ NineThirteenNineGrowingFrame K v (columnSum e K))) ∧
    (s=1 → K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 5=[4,16,14,9,6]) ∧
    (s=1 →
      wordPrefix (columnSum e K) 6=[4,16,14,9,6,17+v] ∧
      DecimalDigits.carry (columnSum e K) 6=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-6)+v=1 ∧
      FourSixteenNineHighSixthEarlierHistory (t-1) K v e) ∧
    (s=0 → DecimalDigits.carry (columnSum e K) K=0 →
      (wordPrefix (columnSum e K) 6=[4,16,14,4,7,3] ∨
       wordPrefix (columnSum e K) 6=[4,16,14,9,6,13]) ∧
      FourSixteenFourteenZeroSixthEarlierHistory (t-1) K e)
    ∧ s=0 ∧ K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      NineThirteenNineGrowingFrame K v (columnSum e K)
    ∧ EighteenFourThirteenRefinedFrame (t-1) K v e

theorem refine_nine_thirteen_nine_growing_second_bit
    (t L v s : Nat) (d : Nat → Nat) (hv : v<2)
    (old : NineThirteenNineZeroSixthGrowingHistory t L v s d) :
    NineThirteenNineGrowingSecondBitHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe⟩ := old
  have hnew := refine_eighteen_four_thirteen_growing_frame
    (t-1) K v e hK hv he hframe
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe,hnew⟩

theorem nine_thirteen_nine_growing_second_bit_preserves
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineGrowingSecondBitHistory t L v s d) :
    NineThirteenNineZeroSixthGrowingHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe,_hnew⟩ := h
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe⟩

theorem actual_nine_thirteen_nine_growing_second_bit_history
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v]) :
    NineThirteenNineGrowingSecondBitHistory t L v 0 d := by
  have hp' : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*0] := hp
  have old := actual_nine_thirteen_nine_zero_sixth_earlier
    t L v 0 d hL hv (by decide) hd hp'
  have growing := refine_nine_thirteen_nine_zero_sixth_growing
    t L v 0 d rfl old
  exact refine_nine_thirteen_nine_growing_second_bit t L v 0 d hv growing

#print axioms refine_nine_thirteen_nine_growing_second_bit
#print axioms nine_thirteen_nine_growing_second_bit_preserves
#print axioms actual_nine_thirteen_nine_growing_second_bit_history

end Actual196NineThirteenNineGrowingSecondBitHistory
