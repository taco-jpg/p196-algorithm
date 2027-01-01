import P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory
import P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete accepted SAME a0 history, then attach the zero-sixth
continuation to that literal witness when b=c=z=0. No witness is replaced. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenEightZeroSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthHistory
open P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthAZeroHistory
open P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory
set_option autoImplicit false
set_option Elab.async false

def ZeroSixthEightRefinedHistory (t W v : Nat) (d : Nat → Nat) : Prop :=
  AZeroEightLowSixthHistory t W v d ∧
    ∃ e K b c u z n, 11≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      LowSixthEightPorts (columnSum e K) K v 0 b c u z n ∧
      (b=0 → c=0 → z=0 → ZeroSixthGrowingHistory (t-1) K u e)

theorem refine_supplied_azero_eight_zero_sixth_history
    (t W v : Nat) (d : Nat → Nat)
    (history : AZeroEightLowSixthHistory t W v d) :
    ZeroSixthEightRefinedHistory t W v d := by
  have retained := history
  obtain ⟨_old,e,K,b,c,u,z,n,sourceRoom,sameWidth,ce,width,columns,mode,ports⟩ := history
  have branch : b=0 → c=0 → z=0 → ZeroSixthGrowingHistory (t-1) K u e := by
    intro bZero cZero zZero
    have hu : u<2 := ports.1.2.2.2.1
    have word := ports.2.2.2.1
    rw [bZero,cZero,zZero] at word
    change wordPrefix (columnSum e K) 6=[10,4,6,4,4+9*u,0] at word
    exact actual_ten_four_six_four_zero_sixth_growing_history
      (t-1) K u e (by omega) hu ce word
  exact ⟨retained,e,K,b,c,u,z,n,sourceRoom,sameWidth,ce,width,columns,mode,ports,branch⟩

theorem actual_one_five_ten_ten_eight_zero_sixth_history
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,8,3+v]) :
    ZeroSixthEightRefinedHistory t W v d := by
  exact refine_supplied_azero_eight_zero_sixth_history t W v d
    (actual_one_five_ten_ten_eight_low_sixth_azero_history t W v d room hv can word)

theorem zero_sixth_eight_refined_history_forget
    (t W v : Nat) (d : Nat → Nat)
    (history : ZeroSixthEightRefinedHistory t W v d) :
    AZeroEightLowSixthHistory t W v d := by
  exact history.1

#print axioms refine_supplied_azero_eight_zero_sixth_history
#print axioms actual_one_five_ten_ten_eight_zero_sixth_history
#print axioms zero_sixth_eight_refined_history_forget
end P196.Actual196NongrowthAdjacency.OneFiveTenTenEightZeroSixthHistory
