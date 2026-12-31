import P196.Actual196TwoFourteenOuterMiddleRows

/-! Actual5799 fifth bound. Original predecessor, map and carry semantics.
This source is pending native compilation and kernel verification. -/
namespace P196.Actual196NongrowthAdjacency.FiveSevenNineNineFifthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem five_seven_nine_nine_growing_tail
    (s : List Nat) (tail : OverflowTail [7,9,9] s 14 1 1) :
    ∃ p z r, p<2 ∧ z<2 ∧ r<2 ∧ s=[2+9*p,7+9*z,2+9*r] := by
  obtain ⟨A,B,C,p,z,r,n,hs,hA,hB,hC,hp,hz,hr,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3⟩ := overflow_three_view 7 9 9 14 s tail
  obtain ⟨eqA,lowA⟩ := growing_source_balance 5 2 1 A p z
    (by decide) (by decide) (by decide) hA hp hz hy0 hv0 hy1
  rw [lowA,eqA] at hv1
  rw [eqA] at hy1
  obtain ⟨eqB,lowB⟩ := growing_source_balance 2 7 p B z r
    (by decide) (by decide) hp hB hz hr hy1 hv1 hy2
  rw [lowA,lowB,eqB] at hv2
  rw [eqB] at hy2
  obtain ⟨eqC,_lowC⟩ := growing_source_balance 7 2 z C r n
    (by decide) (by decide) hz hC hr hn hy2 hv2 hy3
  refine ⟨p,z,r,hp,hz,hr,?_⟩
  simpa only [eqA,eqB,eqC] using hs

private theorem fifth_bound (U V c r n : Nat)
    (hr : r<2) (hn : n≤1)
    (emission : U=(V+c)%10+(2+9*r+n)%10) : U≤12 := by
  have low : (V+c)%10<10 := Nat.mod_lt _ (by decide)
  have delayed : (2+9*r+n)%10≤3 := by
    have choices : r=0 ∨ r=1 := by omega
    rcases choices with rfl | rfl <;> omega
  omega

theorem actual_five_seven_nine_nine_fifth_le_twelve
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[5,7,9,9]) :
    columnSum d L 4≤12 := by
  have ht := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,oldCan,next,map⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  change nextWidth q K=L at next
  have widthMax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have room : 4≤K := by omega
  have image := (image_four q K L d (by omega) map).trans word
  have three := congrArg (List.take 3) word
  change wordPrefix (columnSum d L) 3=[5,7,9] at three
  have image3 := (image_three q K L d (by omega) map).trans three
  have mode : DecimalDigits.carry q K=1 := by
    by_cases flat : DecimalDigits.carry q K=0
    · have raw := nongrowing_prefix q K 3 [5,7,9] ad (by omega) flat image3
      have source := five_seven_nine_nongrowing_source _ raw
      exact False.elim (actual_two_thirteen_even_large_impossible
        (t-1) K 0 e room (by decide) oldCan source)
    · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
  obtain ⟨first,tail⟩ := growing_four_frame 5 7 9 9
    (by decide) (by decide) q K ad room mode image
  change q 0=14 at first
  obtain ⟨p,z,r,_hp,_hz,hr,selected⟩ := five_seven_nine_nine_growing_tail _ tail
  have q3 := congrArg (fun s : List Nat => s.getD 2 0) selected
  change q 3=2+9*r at q3
  have wide : 5≤K := by
    by_cases enough : 5≤K
    · exact enough
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show K-1-0=3 by omega,first,q3] at mirror
      omega
  have upper4 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have delayed := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 by omega,q3] at delayed
  have emission := folded_emission_overflow q K 4 (by omega) mode
  rw [map 4 (by omega),delayed] at emission
  change columnSum d L 4=(q 4+DecimalDigits.carry q 4)%10+
    (2+9*r+DecimalDigits.carry q (K-4))%10 at emission
  exact fifth_bound _ (q 4) (DecimalDigits.carry q 4) r
    (DecimalDigits.carry q (K-4)) hr upper4 emission

#print axioms five_seven_nine_nine_growing_tail
#print axioms actual_five_seven_nine_nine_fifth_le_twelve
end P196.Actual196NongrowthAdjacency.FiveSevenNineNineFifthBound
