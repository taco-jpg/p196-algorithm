import P196.OriginalMotifRankOneTail
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifRankOneTail
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open N152CarrySeparation.CarrySwitchStockCycleReturns (cycleStockShift actualStock)
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
set_option autoImplicit false
#check (unique_none_rank_le_one :
  ∀ (d : Nat) (p : Fin d → Option Nat),
    (∀ i j : Fin d, p i = none → p j = none → i = j) →
    infiniteRank d p ≤ 1)
#check (late_attachment_actual_rank_one :
  ∀ (q : Nat → Nat) (L threshold : Nat), Admissible L q →
    ∀ (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat),
      (C.frame v).motif ≠ [] →
      foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 = (C.frame v).word k →
      ∀ (c : Candidate), ActualProfile q L threshold c → rank c = 1)
#check (late_attachment_actual_single_stock_tail :
  ∀ (q : Nat → Nat) (L B threshold : Nat), Admissible L q →
    (∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) →
    ∀ (u : Nat) {r : Nat} (C : MotifDynamics r) (v : Fin r) (k : Nat),
      (C.frame v).motif ≠ [] →
      foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 = (C.frame v).word k →
      ∀ (c : Candidate), ActualProfile q L threshold c →
        ∃ d : Candidate, ActualProfile q L threshold d ∧ rank d = 1 ∧
          ∃ a p G : Nat,
            0 < p ∧
            (∀ j : Nat, iterate profileSuccessor (a+p+j) d =
              iterate profileSuccessor (a+j) d) ∧
            G = profileGrowthCount (iterate profileSuccessor a d) p ∧
            (0 < G ∧ G % 2 = 0 ∧ 2*G ≤ p ∧ p ≤ 4*G ∧ 4 ≤ p) ∧
            (∀ i : Nat,
              0 ≤ cycleStockShift (iterate profileSuccessor a d) p i) ∧
            ∀ T : Nat, ∃ n : Nat, T ≤ n ∧
              (∀ k : Nat,
                Realizes q L threshold (iterate profileSuccessor a d)
                  (2*p+3) (n+p*k)) ∧
              (∀ j : Nat,
                Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
                Reduced (actualRuns q L (n+j)) ∧
                expand (actualRuns q L (n+j)) =
                  halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
                Realizes q L threshold
                  (iterate profileSuccessor j (iterate profileSuccessor a d)) 3 (n+j)) ∧
              (∀ j : Nat,
                rows q L (n+(j+1)) =
                  nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
                fullWidth q L (n+(j+1)) =
                  nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
              (∀ s k i : Nat,
                actualStock q L (iterate profileSuccessor a d) n (s+p*k) i =
                  actualStock q L (iterate profileSuccessor a d) n s i +
                    (k : Int)*cycleStockShift (iterate profileSuccessor a d) p i))
#print axioms P196.OriginalMotifRankOneTail.unique_none_rank_le_one
#print axioms P196.OriginalMotifRankOneTail.late_attachment_actual_rank_one
#print axioms P196.OriginalMotifRankOneTail.late_attachment_actual_single_stock_tail
