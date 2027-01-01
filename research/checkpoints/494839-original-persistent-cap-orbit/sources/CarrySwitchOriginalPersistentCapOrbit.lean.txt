import P196.CarrySwitchOriginalOrbitCluster
import P196.CarrySwitchOriginalPhysicalPeriodicity

/-! Conditional periodicity inside one persistent finite-cap family.
The same actual-row cluster witness transfers a finite cap at reserve above
its value. The existing orbit-cluster alternative then rules out strict rank
increase when the stable orbit is maximal among actual profiles with that cap.
Eventual cap persistence is an explicit hypothesis. Existing ContactWindow
and finite forward witnesses do not supply it.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard37. -/
namespace N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit

open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open N152CarrySeparation.CarrySwitchPhysicalEvolution (halfWidth low)
open N152CarrySeparation.CarrySwitchCofinalProfile (coordinateMatch)
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns actualLengths)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalOrbitCluster
  (CandidateAt OrbitCluster actual_stable_orbit_cluster_alternative)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A finite value at an in-range full-run position of the exact Candidate.
The control, true center, and every other finite/infinite coordinate remain
part of that Candidate. No run-position transport through a step is asserted. -/
def FiniteRunCap (c : Candidate) (k v : Nat) : Prop :=
  ∃ hk : k<c.1.1.length, c.2 ⟨k,hk⟩=some v

private theorem cluster_finite_run_cap
    (q : Nat → Nat) (L threshold : Nat)
    (xs : Nat → Candidate) (u : Candidate) (k v J : Nat)
    (hCap : ∀ j : Nat, J≤j → FiniteRunCap (xs j) k v)
    (hCluster : OrbitCluster q L threshold xs u) :
    FiniteRunCap u k v := by
  obtain ⟨j,n,hJ,hN,hAt,hU⟩ := hCluster (max J (v+1))
  have hLate : J≤j :=
    Nat.le_trans (Nat.le_max_left J (v+1)) hJ
  obtain ⟨hk,hTag⟩ := hCap j hLate
  have hPattern : (xs j).1.1=u.1.1 :=
    hAt.1.2.1.symm.trans hU.1.2.1
  have hkU : k<u.1.1.length := by
    have hLength := congrArg List.length hPattern
    omega
  have hValue : ((actualRuns q L n).getD k (0,0)).2=v := by
    have hFit := hAt.2 ⟨k,hk⟩
    rw [hTag] at hFit
    change ((actualRuns q L n).getD k (0,0)).2=v at hFit
    exact hFit
  have hFit := hU.2 ⟨k,hkU⟩
  cases hTagU : u.2 ⟨k,hkU⟩ with
  | none =>
      rw [hTagU] at hFit
      change max J (v+1)≤((actualRuns q L n).getD k (0,0)).2 at hFit
      have hAbove : v+1≤max J (v+1) := Nat.le_max_right J (v+1)
      omega
  | some a =>
      rw [hTagU] at hFit
      change ((actualRuns q L n).getD k (0,0)).2=a at hFit
      have ha : a=v := hFit.symm.trans hValue
      exact ⟨hkU,hTagU.trans (congrArg some ha)⟩

/-- A stable actual physical-profile orbit that eventually preserves one
finite cap repeats when its rank is maximal within that same actual cap
family. The cap-persistence premise is not inferred from a past contact. -/
theorem actual_persistent_cap_orbit_repeats
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (d : Candidate) (k v J : Nat)
    (hActual : ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j d))
    (hStable : ∀ j : Nat,
      rank (iterate profileSuccessor j d)=rank d)
    (hCap : ∀ j : Nat, J≤j →
      FiniteRunCap (iterate profileSuccessor j d) k v)
    (hMaximal : ∀ u : Candidate, ActualProfile q L threshold u →
      FiniteRunCap u k v → rank u≤rank d) :
    ∃ a p : Nat, 0<p ∧
      ∀ j : Nat, iterate profileSuccessor (a+p+j) d =
        iterate profileSuccessor (a+j) d := by
  rcases actual_stable_orbit_cluster_alternative
      q L B threshold ha hLow profileSuccessor d hActual hStable with
      hRepeat | hHigher
  · exact hRepeat
  · obtain ⟨u,hu,hRank,hCluster⟩ := hHigher
    have hCapU := cluster_finite_run_cap q L threshold
      (fun j => iterate profileSuccessor j d) u k v J hCap hCluster
    have hBound := hMaximal u hu hCapU
    exact False.elim ((Nat.not_lt_of_ge hBound) hRank)

#print axioms actual_persistent_cap_orbit_repeats

end N152CarrySeparation.CarrySwitchOriginalPersistentCapOrbit
