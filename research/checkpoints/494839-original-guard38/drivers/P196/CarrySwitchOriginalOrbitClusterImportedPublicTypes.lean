import P196.CarrySwitchOriginalOrbitCluster

namespace N152CarrySeparation.CarrySwitchOriginalOrbitClusterImportedPublicTypes

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalOrbitCluster
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L threshold : Nat) (c : Candidate) (K n : Nat) :
    CandidateAt q L threshold c K n =
      (ActualControl q L threshold c.1.1 c.1.2 K n ∧
        ∀ i, coordinateMatch (c.2 i) K
          (actualLengths q L c.1.1.length n i)) := rfl

example (q : Nat → Nat) (L threshold : Nat)
    (xs : Nat → Candidate) (u : Candidate) :
    OrbitCluster q L threshold xs u =
      (∀ K : Nat, ∃ j n : Nat, K ≤ j ∧ K ≤ n ∧
        CandidateAt q L threshold (xs j) K n ∧
        CandidateAt q L threshold u K n) := rfl

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (xs : Nat → Candidate)
    (hActual : ∀ j, ActualProfile q L threshold (xs j)) :
    ∃ u : Candidate, ActualProfile q L threshold u ∧
      OrbitCluster q L threshold xs u :=
  cofinal_actual_candidate_cluster q L B threshold ha hLow xs hActual

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (F : Candidate → Candidate) (d : Candidate)
    (hActual : ∀ j, ActualProfile q L threshold (iterate F j d))
    (hStable : ∀ j, rank (iterate F j d) = rank d) :
    (∃ a p : Nat, 0 < p ∧
      ∀ j : Nat, iterate F (a+p+j) d = iterate F (a+j) d) ∨
    ∃ u : Candidate, ActualProfile q L threshold u ∧
      rank d < rank u ∧
      OrbitCluster q L threshold (fun j => iterate F j d) u :=
  actual_stable_orbit_cluster_alternative q L B threshold ha hLow F d hActual hStable

#print axioms N152CarrySeparation.CarrySwitchOriginalOrbitCluster.cofinal_actual_candidate_cluster
#print axioms N152CarrySeparation.CarrySwitchOriginalOrbitCluster.actual_stable_orbit_cluster_alternative

end N152CarrySeparation.CarrySwitchOriginalOrbitClusterImportedPublicTypes
