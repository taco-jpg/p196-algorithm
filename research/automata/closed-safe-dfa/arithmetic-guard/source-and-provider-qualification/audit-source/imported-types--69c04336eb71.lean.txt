import P196.CarrySwitchOriginalCommonWindow

namespace N152CarrySeparation.CarrySwitchOriginalCommonWindow.ImportedPublicTypes

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
open N152CarrySeparation.CarrySwitchConditionedActual
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage

noncomputable section
set_option autoImplicit false

example (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) : Prop :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.Realizes q L threshold c K n

example (q : Nat → Nat) (L threshold : Nat)
    (F : Candidate → Candidate) (c : Candidate)
    (t K n : Nat) : Prop :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.CommonWindow q L threshold F c t K n

example (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) : Downward (Realizes q L threshold c) :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.realizes_downward q L threshold c

example (q : Nat → Nat) (L threshold : Nat)
    (F : Candidate → Candidate) (c : Candidate) (t : Nat) :
    Downward (CommonWindow q L threshold F c t) :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.common_window_downward q L threshold F c t

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)
    (R : Nat → Nat → Prop) (hDown : Downward R)
    (target : Candidate) (hGreatest : GreatestActual q L threshold target)
    (hTarget : Profile
      (fun K n => R K n ∧
        ActualControl q L threshold target.1.1 target.1.2 K n)
      (actualLengths q L target.1.1.length) target.2) :
    ∃ source : Candidate,
      source.1.1.length ≤ 78*(6*B+5)+1 ∧ source.1.2.length ≤ 1 ∧
      GreatestActual q L threshold source ∧
      ActualEdge q L threshold source target ∧
      ConditionedJointActualProfiles q L threshold R
        source.1.1 source.1.2 target.1.1 target.1.2 source.2 target.2 :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.conditioned_greatest_predecessor q L B threshold ha hLow hRank R hDown target hGreatest hTarget

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (F : Candidate → Candidate)
    (hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a) :
    ∀ c, GreatestActual q L threshold c → ∀ t,
      Live (CommonWindow q L threshold F c t) :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.greatest_actual_common_windows q L B threshold ha hLow F hPhysical hRank

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (F : Candidate → Candidate)
    (hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (t T H : Nat) :
    ∃ n, T ≤ n ∧
      (∀ j, j ≤ t →
        FoldedDecimal.Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
        Reduced (actualRuns q L (n+j)) ∧
        expand (actualRuns q L (n+j))=
          halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        Realizes q L threshold (iterate F j c) H (n+j)) ∧
      (∀ j, j < t →
        rows q L (n+(j+1))=
          FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        fullWidth q L (n+(j+1))=
          FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.greatest_actual_common_window_witness q L B threshold ha hLow F hPhysical hRank c hc t T H

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (F : Candidate → Candidate)
    (hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a) :
    ∃ n, ∃ points : Fin n → Candidate,
      0 < n ∧
      (∀ i j, points i = points j → i = j) ∧
      (∀ c, (∃ i, points i = c) ↔ GreatestActual q L threshold c) ∧
      (∀ i, 0 < rank (points i)) ∧
      (∀ i, ∃ j, F (points i) = points j) ∧
      (∀ i j, F (points i) = F (points j) → i = j) ∧
      (∀ i, ActualEdge q L threshold (points i) (F (points i))) ∧
      (∀ i, ∃ p, 0 < p ∧ p ≤ n ∧ iterate F p (points i)=points i) ∧
      (∀ i t, Live (CommonWindow q L threshold F (points i) t)) :=
  N152CarrySeparation.CarrySwitchOriginalCommonWindow.original_periodic_common_window_family q L B threshold ha hLow F hPhysical hRank

#print axioms N152CarrySeparation.CarrySwitchOriginalCommonWindow.realizes_downward
#print axioms N152CarrySeparation.CarrySwitchOriginalCommonWindow.common_window_downward
#print axioms N152CarrySeparation.CarrySwitchOriginalCommonWindow.conditioned_greatest_predecessor
#print axioms N152CarrySeparation.CarrySwitchOriginalCommonWindow.greatest_actual_common_windows
#print axioms N152CarrySeparation.CarrySwitchOriginalCommonWindow.greatest_actual_common_window_witness
#print axioms N152CarrySeparation.CarrySwitchOriginalCommonWindow.original_periodic_common_window_family

end
end N152CarrySeparation.CarrySwitchOriginalCommonWindow.ImportedPublicTypes
