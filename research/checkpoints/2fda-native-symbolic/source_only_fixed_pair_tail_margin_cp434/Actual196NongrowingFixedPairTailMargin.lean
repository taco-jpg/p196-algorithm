import Lean
import P196.CapActualFirstHitNineRunThirtyEightExitObstruction

namespace Actual196NongrowingFixedPairTailMargin
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open CapActualFirstHitNineRunFortyExitObstruction
open CapActualFirstHitNineRunThirtyEightExitObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fixedPairReverse%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunThirtyEightExitObstruction
    (`CapActualFirstHitNineRunThirtyEightExitObstruction ++ n.getId)))

/-- A nongrowing successor of the physical 17/18,17,12 tail has a fixed
adjacent pair at indices 18 and 19, with weight at least 13, without any
premise on column 17. -/
theorem nongrowing_fixed_pair
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 20<L)
    (hmode : carry q L=0) (h18 : 17≤q 18 ∧ q 18≤18)
    (h19 : q 19=17) (h20 : q 20=12) :
    (nextWidth q L=L) ∧
      (15≤nextColumns q L 18 ∧ nextColumns q L 18≤18) ∧
      nextColumns q L 19=16 ∧
      nextColumns q L 18≠9 ∧ nextColumns q L 19≠9 ∧
      13≤digitWeight (nextColumns q L 18)+digitWeight (nextColumns q L 19) := by
  have hl18 := carry_bounded q L ha.2.2.1 18 (by omega)
  have hr18 := (fixedPairReverse% reverse_high_cell) q L 19 ha (by omega) (by omega)
  have he18 := folded_emission_no_overflow q L 18 (by omega) ha.2.2.2.1 hmode
  rw [show L-1-18=L-19 by omega,hr18] at he18
  have hv18 : 15≤nextColumns q L 18 ∧ nextColumns q L 18≤18 := by omega
  have hl19 := (fortyExitPrior% high_forward_carry) q L 18 ha (by omega) (by omega)
  simp only [Nat.reduceAdd] at hl19
  have hr19 := (fixedPairReverse% reverse_high_cell) q L 20 ha (by omega) (by omega)
  have he19 := folded_emission_no_overflow q L 19 (by omega) ha.2.2.2.1 hmode
  rw [show L-1-19=L-20 by omega,h19,hl19,hr19] at he19
  have hv19 : nextColumns q L 19=16 := by
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he19
  have hw : nextWidth q L=L := by simp only [nextWidth,hmode,if_pos]
  refine ⟨hw,hv18,hv19,by omega,by omega,?_⟩
  rw [hv19]
  unfold digitWeight
  omega

#print axioms nongrowing_fixed_pair
end Actual196NongrowingFixedPairTailMargin
