import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196FourteenSourceNineReturnSlice05

/-! SOURCE_ONLY_UNCOMPILED.
The fourth output of a growing [2,8,6,...] prefix is at most ten.
The unused fifth column in the existing seventeen/six obstruction is removed.
Accepted source-balance and equal-balance contracts are reused. -/
namespace P196.Actual196NongrowthAdjacency.TwoEightSixHighGrowingExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn (overflow_uncons)
open Actual196FourteenSourceNineReturnSlice (growing_prefix_frame)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation
  (growing_equal_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem two_eight_six_high_growing_tail_impossible
    (y : Nat) (high : 11≤y) (s : List Nat)
    (history : OverflowTail [8,6,y] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    overflow_uncons history
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2,_coupling⟩ := growing_equal_balance 6 z1 a2 z2 r2
    hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ :=
    overflow_uncons tail2
  have bound := growing_output_bounds 0 z2 y a3 z3 hz2 hz3
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using hv3)
  omega

theorem two_eight_six_high_forward_nongrowing
    (y : Nat) (high : 11≤y) (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 4≤K)
    (image : wordPrefix (nextColumns q K) 4=[2,8,6,y]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [8,6,y] q K ad
      (by change 4≤K; exact room) one image
    have tail : OverflowTail [8,6,y] (segment q 1 3) 11 1 1 := by
      simpa only [SevenColumn.overflowFirst] using frame.2
    exact False.elim (two_eight_six_high_growing_tail_impossible y high _ tail)

#print axioms two_eight_six_high_growing_tail_impossible
#print axioms two_eight_six_high_forward_nongrowing
end P196.Actual196NongrowthAdjacency.TwoEightSixHighGrowingExclusion
