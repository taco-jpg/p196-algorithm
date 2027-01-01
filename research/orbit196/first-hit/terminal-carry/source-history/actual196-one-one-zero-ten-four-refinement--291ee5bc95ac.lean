import Lean
import P196.Actual196TenZeroZeroNineIncomingHistory
import P196.Actual196TwoTwoOneZeroTenIncomingHistory

/-! Keep the complete original OneOneZeroTenFourHistory and refine its
same canonical predecessor. The reflected original width proves K>=5. -/
namespace Actual196OneOneZeroTenFourRefinement

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196TenZeroZeroNineIncomingHistory
open Actual196TwoTwoOneZeroTenIncomingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure OneOneZeroTenFourRefinedHistory
    (t L : Nat) (d : Nat → Nat) : Prop where
  previous : OneOneZeroTenFourHistory t L d
  earlier : ∃ e K D, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    (D=4 ∨ D=14) ∧ wordPrefix (columnSum e K) 5=[10,0,0,9,D] ∧
    OverflowTail [1,0,10,4] (segment (columnSum e K) 1 4) 10 1 1 ∧
    5≤K ∧ D=14 ∧ TenZeroZeroNineActualHistory (t-1) K D e

theorem refine_one_one_zero_ten_four_history
    (t L : Nat) (d : Nat → Nat)
    (old : OneOneZeroTenFourHistory t L d) :
    OneOneZeroTenFourRefinedHistory t L d := by
  have hprevious := old
  obtain ⟨hd,hL,hp,_ht,e,K,D,he,hage,hKL,hw,hcols,ho,hD,hsource,htail⟩ := hprevious
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hindex : L-1-0=4 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hindex] at href
      omega
  have hK5 : 5≤K := by omega
  have hnext := actual_ten_zero_zero_nine_history (t-1) K D e hK5 hD he hsource
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨e,K,D,he,hage,hKL,hw,hcols,ho,hD,hsource,htail,hK5,
    hnext.last_fourteen,hnext⟩

theorem actual_one_one_zero_ten_four_refined_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,1,0,10,4]) :
    OneOneZeroTenFourRefinedHistory t L d := by
  exact refine_one_one_zero_ten_four_history t L d
    (actual_one_one_zero_ten_four_history t L d hL hd hp)

end Actual196OneOneZeroTenFourRefinement

#print axioms Actual196OneOneZeroTenFourRefinement.refine_one_one_zero_ten_four_history
#print axioms Actual196OneOneZeroTenFourRefinement.actual_one_one_zero_ten_four_refined_history
