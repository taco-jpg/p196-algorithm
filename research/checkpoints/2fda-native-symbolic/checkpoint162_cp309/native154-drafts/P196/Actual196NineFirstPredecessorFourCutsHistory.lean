import P196.Actual196EighteenTenEightOneThreeFifteenCuts
import P196.CapActualNineTenNineNineFourNineTenPredecessorHistory

/-! Retain the complete selected Nine history and its SAME actual predecessor.
The old nineteen-word membership, full map, both modes, age, width, reflected
compatibility and terminal carry remain. The four newly excluded words are
removed from this SAME predecessor; only the13 word is present in the old
nineteen-word list. The other eighteen alternatives remain unresolved. -/
namespace Actual196NineFirstPredecessorFourCutsHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196EighteenTenEightOneThreeFifteenCuts
open CapActualNineTenNineNineFourNineTenPredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NineFirstPredecessorFourCutsHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  NineTenNineNineFourNineTenPredecessorHistory t L d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧
  wordPrefix (columnSum d L) 7=[9,10,9,9,4,9,10] ∧ 8≤L ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L)) ∧
    wordPrefix (columnSum e K) 7∈RemainingSevenWords ∧
    LongCompatible [9,10,9,9,4,9,10] (wordPrefix (columnSum e K) 7) ∧
    forwardPrefix (wordPrefix (columnSum e K) 7)
      (DecimalDigits.carry (columnSum e K) (K-7))=[9,10,9,9,4,9,10] ∧
    ∀ W : Nat, (W=5 ∨ W=12 ∨ W=13 ∨ W=14) →
      wordPrefix (columnSum e K) 7≠[18,10,8,1,3,15,W]

theorem refine_nine_first_predecessor_four_cuts
    (t L : Nat) (d : Nat → Nat)
    (old : NineTenNineNineFourNineTenPredecessorHistory t L d) :
    NineFirstPredecessorFourCutsHistory t L d := by
  have hprevious := old
  obtain ⟨hd,hL,hp,hL8,e,K,he,heAge,hK,heWidth,heMap,
    heModes,hremaining,hcompat,hforward⟩ := old
  have hcut : ∀ W : Nat, (W=5 ∨ W=12 ∨ W=13 ∨ W=14) →
      wordPrefix (columnSum e K) 7≠[18,10,8,1,3,15,W] := by
    intro W hW hprefix
    exact actual_eighteen_ten_eight_one_three_fifteen_impossible
      (t-1) K W e hK hW he hprefix
  exact ⟨hprevious,hd,hL,hp,hL8,e,K,he,heAge,hK,heWidth,heMap,
    heModes,hremaining,hcompat,hforward,hcut⟩

theorem actual_nine_first_predecessor_four_cuts
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,10,9,9,4,9,10]) :
    NineFirstPredecessorFourCutsHistory t L d := by
  exact refine_nine_first_predecessor_four_cuts t L d
    (actual_nine_ten_nine_nine_four_nine_ten_predecessor t L d hL hd hp)

end Actual196NineFirstPredecessorFourCutsHistory

#print axioms Actual196NineFirstPredecessorFourCutsHistory.refine_nine_first_predecessor_four_cuts
#print axioms Actual196NineFirstPredecessorFourCutsHistory.actual_nine_first_predecessor_four_cuts
