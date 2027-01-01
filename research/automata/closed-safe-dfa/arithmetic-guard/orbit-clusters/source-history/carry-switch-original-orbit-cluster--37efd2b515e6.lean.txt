import P196.CarrySwitchConditionedActual
import P196.CarrySwitchOriginalPeriodicFamily

/-! Original-row clusters of one cofinal sequence of full Candidates.
The extraction retains the sequence index and original time simultaneously.
A stable-rank forward orbit either repeats as a full Candidate or has a
strictly higher-rank actual cluster along that same orbit. No fixed finite
contact coordinate or physical wire is assumed to persist.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalOrbitCluster

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchGlobalRankTransport
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchConditionedActual (conditioned_actual_profile)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate iterate_add)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- One complete Candidate realized at the supplied original time and reserve. -/
def CandidateAt (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) : Prop :=
  ActualControl q L threshold c.1.1 c.1.2 K n ∧
    ∀ i, coordinateMatch (c.2 i) K
      (actualLengths q L c.1.1.length n i)

/-- Both profiles use the SAME original row. The sequence index and original
time tend to infinity together with every infinite-coordinate reserve. -/
def OrbitCluster (q : Nat → Nat) (L threshold : Nat)
    (xs : Nat → Candidate) (u : Candidate) : Prop :=
  ∀ K : Nat, ∃ j n : Nat, K ≤ j ∧ K ≤ n ∧
    CandidateAt q L threshold (xs j) K n ∧
    CandidateAt q L threshold u K n

/-- Qualified conditioned extraction applied to late members of an arbitrary
sequence of actual full Candidates. No independent realizations are joined. -/
theorem cofinal_actual_candidate_cluster
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (xs : Nat → Candidate)
    (hActual : ∀ j, ActualProfile q L threshold (xs j)) :
    ∃ u : Candidate, ActualProfile q L threshold u ∧
      OrbitCluster q L threshold xs u := by
  let R : Nat → Nat → Prop := fun K n =>
    ∃ j : Nat, K ≤ j ∧ CandidateAt q L threshold (xs j) K n
  have hDown : Downward R := by
    intro A C n hAC h
    obtain ⟨j,hCj,hAt⟩ := h
    refine ⟨j,Nat.le_trans hAC hCj,hAt.1,?_⟩
    intro i
    exact coordinateMatch_downward ((xs j).2 i) A C
      (actualLengths q L (xs j).1.1.length n i) hAC (hAt.2 i)
  have hLive : Live R := by
    intro K
    obtain ⟨n,hn,hControl,hMatch⟩ := hActual K K
    exact ⟨n,hn,K,Nat.le_refl K,hControl,hMatch⟩
  obtain ⟨pattern,center,hPattern,hCenter,p,hJoint⟩ :=
    conditioned_actual_profile q L B threshold ha hLow R hDown hLive
  let u : Candidate := ⟨(pattern,center),p⟩
  refine ⟨u,?_,?_⟩
  · intro K
    obtain ⟨n,hn,⟨hR,hControl⟩,hMatch⟩ := hJoint K
    exact ⟨n,hn,hControl,hMatch⟩
  · intro K
    obtain ⟨n,hn,⟨hR,hControl⟩,hMatch⟩ := hJoint K
    obtain ⟨j,hKj,hAt⟩ := hR
    exact ⟨j,n,hKj,hn,hAt,hControl,hMatch⟩

/- A bound for the finite entries of this one profile. The generic cofinal
selection and maximal-profile principles are imported, not reproved. -/
private theorem finite_value_bound (d : Nat) :
    ∀ p : Fin d → Option Nat,
      ∃ M : Nat, ∀ i a, p i = some a → a < M := by
  induction d with
  | zero =>
      intro p
      refine ⟨0,?_⟩
      intro i
      exact Fin.elim0 i
  | succ d ih =>
      intro p
      obtain ⟨M,hM⟩ := ih (fun i => p i.succ)
      refine ⟨max M ((p 0).getD 0+1),?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · intro a ha
        have hValue : (p 0).getD 0 = a :=
          congrArg (fun o : Option Nat => o.getD 0) ha
        have hHead : a < (p 0).getD 0+1 := by omega
        exact Nat.lt_of_lt_of_le hHead
          (Nat.le_max_right M ((p 0).getD 0+1))
      · intro j a ha
        exact Nat.lt_of_lt_of_le (hM j a ha)
          (Nat.le_max_left M ((p 0).getD 0+1))

/- Rank equality alone does not identify finite values. The SAME-vector
realization and the target's strict finite-value bound supply that fact. -/
private theorem profiles_equal_of_joint_realization
    (d K : Nat) (p u : Fin d → Option Nat) (x : Fin d → Nat)
    (hBound : ∀ i a, u i = some a → a < K)
    (hP : ∀ i, coordinateMatch (p i) K (x i))
    (hU : ∀ i, coordinateMatch (u i) K (x i))
    (hRank : infiniteRank d u ≤ infiniteRank d p) :
    p = u := by
  have hExt : Extends p u := by
    intro i hpi
    cases hui : u i with
    | none => rfl
    | some a =>
        have hLarge : K ≤ x i := by
          simpa only [hpi,coordinateMatch] using hP i
        have hFixed : x i = a := by
          simpa only [hui,coordinateMatch] using hU i
        have hSmall := hBound i a hui
        omega
  have hBack : Extends u p :=
    extends_reverse_of_rank_le d p u hExt hRank
  funext i
  cases hpi : p i with
  | none =>
      exact (hExt i hpi).symm
  | some b =>
      cases hui : u i with
      | none =>
          have h := hBack i hui
          rw [hpi] at h
          contradiction
      | some a =>
          have hPValue : x i = b := by
            simpa only [hpi,coordinateMatch] using hP i
          have hUValue : x i = a := by
            simpa only [hui,coordinateMatch] using hU i
          exact congrArg some (by omega : b = a)

private theorem candidates_equal_of_joint_realization
    (q : Nat → Nat) (L threshold K n : Nat) (c u : Candidate)
    (hBound : ∀ i a, u.2 i = some a → a < K)
    (hc : CandidateAt q L threshold c K n)
    (hu : CandidateAt q L threshold u K n)
    (hRank : rank u ≤ rank c) :
    c = u := by
  rcases c with ⟨⟨sourcePattern,sourceCenter⟩,sourceProfile⟩
  rcases u with ⟨⟨targetPattern,targetCenter⟩,targetProfile⟩
  have hPattern : sourcePattern = targetPattern :=
    hc.1.2.1.symm.trans hu.1.2.1
  have hCenter : sourceCenter = targetCenter :=
    hc.1.2.2.symm.trans hu.1.2.2
  cases hPattern
  cases hCenter
  have hProfiles : sourceProfile = targetProfile :=
    profiles_equal_of_joint_realization sourcePattern.length K
      sourceProfile targetProfile
      (actualLengths q L sourcePattern.length n)
      hBound hc.2 hu.2 hRank
  cases hProfiles
  rfl

private theorem injective_cluster_rank_strict
    (q : Nat → Nat) (L threshold r : Nat)
    (xs : Nat → Candidate) (u : Candidate)
    (hRanks : ∀ j, rank (xs j) = r)
    (hInjective : ∀ a b, xs a = xs b → a = b)
    (hCluster : OrbitCluster q L threshold xs u) :
    r < rank u := by
  apply Classical.byContradiction
  intro hNot
  have hLe : rank u ≤ r := by omega
  obtain ⟨M,hM⟩ := finite_value_bound u.1.1.length u.2
  obtain ⟨j,n,hMj,hMn,hJ,hU⟩ := hCluster M
  have hRankJ : rank u ≤ rank (xs j) := by
    rw [hRanks j]
    exact hLe
  have hEqual : xs j = u :=
    candidates_equal_of_joint_realization q L threshold M n
      (xs j) u hM hJ hU hRankJ
  obtain ⟨k,m,hKk,hKm,hK,hU'⟩ := hCluster (max M (j+1))
  have hM' : ∀ i a, u.2 i = some a → a < max M (j+1) := by
    intro i a ha
    exact Nat.lt_of_lt_of_le (hM i a ha) (Nat.le_max_left M (j+1))
  have hRankK : rank u ≤ rank (xs k) := by
    rw [hRanks k]
    exact hLe
  have hEqual' : xs k = u :=
    candidates_equal_of_joint_realization q L threshold (max M (j+1)) m
      (xs k) u hM' hK hU' hRankK
  have hIndex : j = k :=
    hInjective j k (hEqual.trans hEqual'.symm)
  have hGap : j+1 ≤ k :=
    Nat.le_trans (Nat.le_max_right M (j+1)) hKk
  omega

/-- A stable-rank actual forward orbit either has an exact periodic full
Candidate tail, or a strictly larger-rank actual cluster with cofinal joint
realizations of members of THIS orbit. The latter is not an arbitrary
maximal-mask extension and does not assert a preserved changing finite cap. -/
theorem actual_stable_orbit_cluster_alternative
    (q : Nat → Nat) (L B threshold : Nat)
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
      OrbitCluster q L threshold (fun j => iterate F j d) u := by
  classical
  let xs : Nat → Candidate := fun j => iterate F j d
  by_cases hRepeat : ∃ a b : Nat, a < b ∧ xs a = xs b
  · obtain ⟨a,b,hab,hEqual⟩ := hRepeat
    have hReturn : iterate F (a+(b-a)) d = iterate F a d := by
      have hSum : a+(b-a)=b := by omega
      rw [hSum]
      exact hEqual.symm
    left
    refine ⟨a,b-a,by omega,?_⟩
    intro j
    calc
      iterate F (a+(b-a)+j) d =
          iterate F j (iterate F (a+(b-a)) d) :=
        iterate_add F (a+(b-a)) j d
      _ = iterate F j (iterate F a d) :=
        congrArg (iterate F j) hReturn
      _ = iterate F (a+j) d := (iterate_add F a j d).symm
  · have hInjective : ∀ a b : Nat, xs a = xs b → a = b := by
      intro a b hEqual
      by_cases hlt : a < b
      · exact False.elim (hRepeat ⟨a,b,hlt,hEqual⟩)
      · by_cases hgt : b < a
        · exact False.elim (hRepeat ⟨b,a,hgt,hEqual.symm⟩)
        · omega
    obtain ⟨u,hu,hCluster⟩ :=
      cofinal_actual_candidate_cluster q L B threshold ha hLow xs hActual
    right
    exact ⟨u,hu,injective_cluster_rank_strict q L threshold (rank d)
      xs u hStable hInjective hCluster,hCluster⟩

#print axioms cofinal_actual_candidate_cluster
#print axioms actual_stable_orbit_cluster_alternative

end N152CarrySeparation.CarrySwitchOriginalOrbitCluster
