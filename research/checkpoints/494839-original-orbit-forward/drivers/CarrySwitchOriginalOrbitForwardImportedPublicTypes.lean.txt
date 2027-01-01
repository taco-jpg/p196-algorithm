import P196.CarrySwitchOriginalOrbitForward

namespace N152CarrySeparation.CarrySwitchOriginalOrbitForwardImportedPublicTypes

open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalOrbitCluster (OrbitCluster)
open N152CarrySeparation.CarrySwitchOriginalOrbitForward
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (d u : Candidate)
    (hCluster : OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d) u) :
    OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d) (profileSuccessor u) :=
  orbit_cluster_successor q L threshold ha d u hCluster

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (d u : Candidate)
    (hCluster : OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d) u) :
    ∀ h : Nat, OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d)
      (iterate profileSuccessor h u) :=
  orbit_cluster_forward_iterates q L threshold ha d u hCluster

#print axioms N152CarrySeparation.CarrySwitchOriginalOrbitForward.orbit_cluster_successor
#print axioms N152CarrySeparation.CarrySwitchOriginalOrbitForward.orbit_cluster_forward_iterates

end N152CarrySeparation.CarrySwitchOriginalOrbitForwardImportedPublicTypes
