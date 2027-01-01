import P196.CarrySwitchOriginalCofinalCapOrbit

namespace N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit.ImportedPublicTypes

open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open N152CarrySeparation.CarrySwitchPhysicalEvolution (halfWidth low)
open N152CarrySeparation.CarrySwitchCofinalProfile (coordinateMatch)
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns actualLengths)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalOrbitCluster
  (CandidateAt OrbitCluster actual_stable_orbit_cluster_alternative)
open N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit (FiniteRunCap)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate iterate_add)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit

example
    (d : Candidate) (k v : Nat)
    (hReturns : ∀ K : Nat, ∃ j : Nat, K≤j ∧
      FiniteRunCap (iterate profileSuccessor j d) k v) :
    ∃ a : Nat, ∃ G : Candidate → Candidate, ∃ times : Nat → Nat,
      times 0=a ∧
      (∀ c : Candidate, ∃ s : Nat, 0<s ∧
        G c=iterate profileSuccessor s c) ∧
      (∀ r s : Nat, r<s → times r<times s) ∧
      (∀ s : Nat,
        iterate G s (iterate profileSuccessor a d)=
          iterate profileSuccessor (times s) d) ∧
      ∀ s : Nat,
        FiniteRunCap (iterate G s (iterate profileSuccessor a d)) k v :=
  cofinal_cap_return_orbit d k v hReturns

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (d : Candidate) (k v : Nat)
    (hActual : ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j d))
    (hStable : ∀ j : Nat,
      rank (iterate profileSuccessor j d)=rank d)
    (hReturns : ∀ K : Nat, ∃ j : Nat, K≤j ∧
      FiniteRunCap (iterate profileSuccessor j d) k v)
    (hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →
      FiniteRunCap u k v → rank u≤rank d) :
    ∃ a p : Nat, 0<p ∧
      ∀ j : Nat, iterate profileSuccessor (a+p+j) d =
        iterate profileSuccessor (a+j) d :=
  actual_cofinal_cap_orbit_repeats q L B threshold ha hLow
    d k v hActual hStable hReturns hMaximal

#print axioms N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit.cofinal_cap_return_orbit
#print axioms N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit.actual_cofinal_cap_orbit_repeats

end N152CarrySeparation.CarrySwitchOriginalCofinalCapOrbit.ImportedPublicTypes
