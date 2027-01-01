import P196.Actual196FifteenNineTwelveLowerFourthSixAncestor
import P196.Actual196FifteenNineTwelveUpperFourthObstruction

/-! Refine the SAME lower-fourth actual source in the complete prior history. -/
namespace Actual196FirstFamilyLowerFourthSixAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail)
open Actual196FifteenNineTwelveLowerFourthSixAncestor
open Actual196FifteenNineTwelveUpperFourthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def LowerFourthSixActualHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  LowerFourthZeroSixthHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    LowerFourthSixAncestorHistory (t-1) K e ∧ t-1<t

theorem refine_lower_fourth_six_actual
    (t L T : Nat) (d : Nat → Nat)
    (old : LowerFourthZeroSixthHistory t L T d) :
    LowerFourthSixActualHistory t L T d := by
  obtain ⟨e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hprior,hage⟩ := old.2
  have hnew := refine_lower_fourth_six_ancestor (t-1) K e hprior
  exact ⟨old,e,K,he,hKL,hK,hw,hcols,hmode,hprefix,htail,hnew,hage⟩

end Actual196FirstFamilyLowerFourthSixAncestor

#print axioms Actual196FirstFamilyLowerFourthSixAncestor.refine_lower_fourth_six_actual
