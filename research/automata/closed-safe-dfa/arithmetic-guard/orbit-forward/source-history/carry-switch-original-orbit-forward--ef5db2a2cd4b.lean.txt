import P196.CarrySwitchOriginalOrbitCluster
import P196.CarrySwitchOriginalNondepletingTail

/-! Forward closure of the joint original-row orbit-cluster relation.
The two supplied realizations share one original row. Raising reserve by two
allows the accepted physical one-step theorem to advance both on that same
history, while the cofinal orbit index advances by one. Iteration keeps the
limit orbit inside the cluster family of the original forward orbit.
No changing finite cap is asserted to persist.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard37. -/
namespace N152CarrySeparation.CarrySwitchOriginalOrbitForward

open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow
  (Realizes realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity
  (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalNondepletingTail
  (original_realizes_step_with_reserve)
open N152CarrySeparation.CarrySwitchOriginalOrbitCluster
  (CandidateAt OrbitCluster)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A joint actual cluster advances by the concrete original successor.
The witnesses move from (j,n) to (j+1,n+1), never to independent rows. -/
theorem orbit_cluster_successor
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (d u : Candidate)
    (hCluster : OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d) u) :
    OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d) (profileSuccessor u) := by
  intro K
  let R : Nat := max K 1+2
  have hK : K ≤ max K 1 := Nat.le_max_left K 1
  have hOne : 1 ≤ max K 1 := Nat.le_max_right K 1
  have hPositive : 0 < max K 1 := by omega
  have hKR : K ≤ R := by
    dsimp only [R]
    omega
  obtain ⟨j,n,hJ,hN,hAtD,hAtU⟩ := hCluster R
  have hD : Realizes q L threshold (iterate profileSuccessor j d)
      (max K 1+2) n := hAtD
  have hU : Realizes q L threshold u (max K 1+2) n := hAtU
  have hDNext := original_realizes_step_with_reserve q L threshold ha
    (iterate profileSuccessor j d) (max K 1) n hPositive hD
  have hUNext := original_realizes_step_with_reserve q L threshold ha
    u (max K 1) n hPositive hU
  refine ⟨j+1,n+1,by omega,by omega,?_,?_⟩
  · change Realizes q L threshold
      (profileSuccessor (iterate profileSuccessor j d)) K (n+1)
    exact realizes_downward q L threshold
      (profileSuccessor (iterate profileSuccessor j d))
      K (max K 1) (n+1) hK hDNext
  · change Realizes q L threshold (profileSuccessor u) K (n+1)
    exact realizes_downward q L threshold (profileSuccessor u)
      K (max K 1) (n+1) hK hUNext

/-- Every finite successor of the cluster remains a joint actual cluster of
the SAME original forward orbit. Each claim retains cofinal original times
and cofinal original-orbit indices. -/
theorem orbit_cluster_forward_iterates
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (d u : Candidate)
    (hCluster : OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d) u) :
    ∀ h : Nat, OrbitCluster q L threshold
      (fun j => iterate profileSuccessor j d)
      (iterate profileSuccessor h u) := by
  intro h
  induction h with
  | zero =>
      exact hCluster
  | succ h ih =>
      change OrbitCluster q L threshold
        (fun j => iterate profileSuccessor j d)
        (profileSuccessor (iterate profileSuccessor h u))
      exact orbit_cluster_successor q L threshold ha d
        (iterate profileSuccessor h u) ih

#print axioms orbit_cluster_successor
#print axioms orbit_cluster_forward_iterates

end N152CarrySeparation.CarrySwitchOriginalOrbitForward
