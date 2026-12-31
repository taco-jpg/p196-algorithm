import P196.Actual196NineThirteenNineGrowingSecondBitHistory
import P196.Actual196EighteenThirteenFiveForcedReturn

/-! Composition only. The old existential history is retained as a literal
prefix, and its SAME e,K receives the forced high-return frame. -/
namespace Actual196NineThirteenNineGrowingHighReturnHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthGrowing
open Actual196EighteenFourThirteenGrowingRefinement
open Actual196NineThirteenNineGrowingSecondBitHistory
open Actual196EighteenThirteenFiveForcedReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NineThirteenNineGrowingHighReturnHistory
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
    ∧ EighteenThirteenFiveForcedFrame (t-1) K v e

theorem refine_nine_thirteen_nine_growing_high_return
    (t L v s : Nat) (d : Nat → Nat)
    (old : NineThirteenNineGrowingSecondBitHistory t L v s d) :
    NineThirteenNineGrowingHighReturnHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe,hsecond⟩ := old
  have hnew := refine_eighteen_thirteen_five_forced_frame
    (t-1) K v e hsecond
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe,hsecond,hnew⟩

theorem nine_thirteen_nine_growing_high_return_preserves
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineGrowingHighReturnHistory t L v s d) :
    NineThirteenNineGrowingSecondBitHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe,hsecond,_hnew⟩ := h
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hKL,hg,hframe,hsecond⟩

theorem actual_nine_thirteen_nine_growing_high_return_history
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v]) :
    NineThirteenNineGrowingHighReturnHistory t L v 0 d :=
  refine_nine_thirteen_nine_growing_high_return t L v 0 d
    (actual_nine_thirteen_nine_growing_second_bit_history t L v d hL hv hd hp)

#print axioms refine_nine_thirteen_nine_growing_high_return
#print axioms nine_thirteen_nine_growing_high_return_preserves
#print axioms actual_nine_thirteen_nine_growing_high_return_history

end Actual196NineThirteenNineGrowingHighReturnHistory
