import Lean
import P196.CapActualFirstHitNineRunThirtyEightExitObstruction
import P196.Actual196FirstGrowingFifteenETwoCoupling

namespace Actual196GrowingTailPredecessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open CapActualFirstHitNineRunThirtyEightExitObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "tailPredReverse%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunThirtyEightExitObstruction
    (`CapActualFirstHitNineRunThirtyEightExitObstruction ++ n.getId)))

macro "tailPredGrowing%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoCoupling
    (`Actual196FirstGrowingFifteenETwoCoupling ++ n.getId)))

/-- Necessary predecessor restriction for a growing tail that can be
followed by a GrowingLow step. No premise on column 17 is imposed. -/
theorem growing_tail_predecessor
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 20<L)
    (hg : carry q L=1) (h18 : 17≤q 18 ∧ q 18≤18)
    (h19 : q 19=17) (h20 : q 20=12)
    (hlow : GrowingLow (nextColumns q L) (nextWidth q L)) :
    q 18=17 ∧
      (q 17=1 ∨ q 17=2 ∨ q 17=3 ∨ q 17=10 ∨ q 17=11 ∨ q 17=12) := by
  have hwidth : L≤nextWidth q L := by
    unfold nextWidth
    split <;> omega
  have han := admissible_next q L ha
  have he19 := ordinary_adjacent_emission q L 18 ha hg (by omega)
    (by omega) (by simpa only [Nat.reduceAdd] using (show q 19≠9 by omega))
  have he20 := ordinary_adjacent_emission q L 19 ha hg (by omega)
    (by omega) (by simpa only [Nat.reduceAdd] using (show q 20≠9 by omega))
  have hv20 : nextColumns q L 20=11 := by
    simpa only [Nat.reduceAdd,h19,h20,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he20
  have h18eq : q 18=17 := by
    by_contra hn
    have hh : q 18=18 := by omega
    have hv19 : nextColumns q L 19=17 := by
      simpa only [Nat.reduceAdd,hh,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he19
    have hs := growing_low_ordinary_weight_bound (nextColumns q L)
      (nextWidth q L) 19 han hlow (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,hv20] using (show (11:Nat)≠9 by decide))
    rw [hv19,show 19+1=20 by decide,hv20] at hs
    unfold digitWeight at hs
    omega
  refine ⟨h18eq,?_⟩
  have hv19 : nextColumns q L 19=16 := by
    simpa only [Nat.reduceAdd,h18eq,h19,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he19
  have h17bound := ha.2.2.1 17 (by omega)
  by_cases hnine : q 17=9
  · have hl18 := carry_bounded q L ha.2.2.1 18 (by omega)
    have hr18 := (tailPredReverse% reverse_high_cell) q L 18 ha (by omega) (by omega)
    have he18 := (tailPredGrowing% growing_emission) q L 18 ha (by omega) (by decide) hg
    change nextColumns q L 18=(q 18+carry q 18)%10+
      (q 17+carry q (L-18))%10 at he18
    rw [h18eq,hnine,hr18] at he18
    have hv18 : 7≤nextColumns q L 18 ∧ nextColumns q L 18≤8 := by omega
    have hs := growing_low_ordinary_weight_bound (nextColumns q L)
      (nextWidth q L) 18 han hlow (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,hv19] using (show (16:Nat)≠9 by decide))
    rw [show 18+1=19 by decide,hv19] at hs
    unfold digitWeight at hs
    omega
  · have he18 := ordinary_adjacent_emission q L 17 ha hg (by omega)
      hnine (by simpa only [Nat.reduceAdd] using (show q 18≠9 by omega))
    have hv18 : nextColumns q L 18 = digitWeight (q 17)+8 := by
      simpa only [Nat.reduceAdd,h18eq,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he18
    have hw : 1≤digitWeight (q 17) ∧ digitWeight (q 17)≤3 := by
      by_cases hz : nextColumns q L 18=9
      · omega
      · have hs := growing_low_ordinary_weight_bound (nextColumns q L)
          (nextWidth q L) 18 han hlow (by omega) hz
          (by simpa only [Nat.reduceAdd,hv19] using (show (16:Nat)≠9 by decide))
        have hnBound := han.2.2.1 18 (by omega)
        rw [show 18+1=19 by decide,hv19] at hs
        unfold digitWeight at hs
        omega
    unfold digitWeight at hw
    omega

#print axioms growing_tail_predecessor
end Actual196GrowingTailPredecessor
