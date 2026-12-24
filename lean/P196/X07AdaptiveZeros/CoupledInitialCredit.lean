import P196.X07AdaptiveZeros.CoupledInitialSlack

/-! Propagate any established two-step credit for the existing conditional
coupled clock budget. The initial inequality is an explicit premise;
no stronger initial constant is asserted here. The accepted total live
step supplies the same singleton and empty-gap treatment unchanged. -/
namespace X07AdaptiveZeros.CoupledRankBudget
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Propagate the credit using the accepted total live step and actual
width law. Its singleton and empty-gap cases are reused unchanged. -/
theorem regular_coupled_clock_credit_trajectory
    (hOld : FrontTripleBudget frontTripleWidthPotential)
    (hBase : BaseChecks) (hLocal : LocalChecks)
    (r h : Nat) (hr : 20≤r) (hh : 2≤h)
    (C : Nat)
    (hstart :
      183*(2*gapLength (8,r))+liveFrontFourGapPotential clockPotential
        (regularColumns r) (phaseWord 16 r).length 8 r 2+
        850*(phaseWord 16 r).length+C ≤
      183*(2*gapLength (regularGap r 2))+liveFrontFourGapPotential clockPotential
        (regularColumns r) (phaseWord 16 r).length 8 r 0+
        850*(iterPairs (regularColumns r) (phaseWord 16 r).length 2).1) :
    183*(2*gapLength (8,r))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r h+
      850*(phaseWord 16 r).length+C ≤
    183*(2*gapLength (regularGap r h))+liveFrontFourGapPotential clockPotential
      (regularColumns r) (phaseWord 16 r).length 8 r 0+
      850*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 := by
  induction h with
  | zero => omega
  | succ h ih =>
      by_cases hone : h=1
      · subst h
        simpa only [Nat.reduceAdd] using hstart
      · have ih' := ih (by omega)
        let q := regularColumns r
        let L := (phaseWord 16 r).length
        have ha : Admissible L q := regular_admissible r
        have hlen : L=2*r+10 := phase16_length r (by omega)
        have haCurrent := CarryHistory.iterPairs_admissible q L h ha
        have hloCurrent := gapBounds_lower q L 8 r h
        have hhiCurrent := gapBounds_upper q L 8 r h
        have hwidthCurrent := PaperBandBudgets.iter_width q L h ha
        have hzeroCurrent := zero_gap_trajectory q L 8 r h ha (by omega)
          (fun i hi hj => phase16_zero_columns r i hr hi hj)
        have hstep := live_front_four_potential_step 183 425 clockPotential
          (coupled_rank_clock_budget hOld hBase hLocal)
          (iterPairs q L h).2 (iterPairs q L h).1 (gapBounds q L 8 r h)
          haCurrent (by omega) (by omega) hzeroCurrent
        have hwidthNext := PaperLowCenters.width_add_carry
          (iterPairs q L h).2 (iterPairs q L h).1 haCurrent
        change (iterPairs q L (h+1)).1=(iterPairs q L h).1+
          carry (iterPairs q L h).2 (iterPairs q L h).1 at hwidthNext
        change 183*(2*gapLength (regularGap r h))+
            liveFrontFourGapPotential clockPotential q L 8 r (h+1)≤
          183*(2*gapLength (regularGap r (h+1)))+
            liveFrontFourGapPotential clockPotential q L 8 r h+
              850*carry (iterPairs q L h).2 (iterPairs q L h).1 at hstep
        change 183*(2*gapLength (8,r))+
            liveFrontFourGapPotential clockPotential q L 8 r (h+1)+850*L+C≤
          183*(2*gapLength (regularGap r (h+1)))+
            liveFrontFourGapPotential clockPotential q L 8 r 0+
              850*(iterPairs q L (h+1)).1
        change 183*(2*gapLength (8,r))+
            liveFrontFourGapPotential clockPotential q L 8 r h+850*L+C≤
          183*(2*gapLength (regularGap r h))+
            liveFrontFourGapPotential clockPotential q L 8 r 0+
              850*(iterPairs q L h).1 at ih'
        omega

#print axioms regular_coupled_clock_credit_trajectory
end X07AdaptiveZeros.CoupledRankBudget
