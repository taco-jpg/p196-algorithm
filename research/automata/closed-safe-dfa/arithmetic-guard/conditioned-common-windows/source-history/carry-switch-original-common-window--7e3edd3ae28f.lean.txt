import P196.CarrySwitchOriginalPeriodicFamily
import P196.CarrySwitchConditionedActual

/-!
Common finite actual windows along the conditional greatest-profile orbit.
The whole future window is retained as a downward target condition.
The physical successor identification and rank nonincrease remain explicit;
no pointwise successor law, complete-row recurrence or P196 claim is added.
A window of duration t contains the t+1 original rows n,...,n+t.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchOriginalCommonWindow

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- One full profile is realized at an exact original time with reserve K. -/
def Realizes (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) : Prop :=
  ActualControl q L threshold c.1.1 c.1.2 K n ∧
    ∀ i, coordinateMatch (c.2 i) K
      (actualLengths q L c.1.1.length n i)

/-- Every row in one finite orbit segment uses the SAME start and reserve. -/
def CommonWindow (q : Nat → Nat) (L threshold : Nat)
    (F : Candidate → Candidate) (c : Candidate)
    (t K n : Nat) : Prop :=
  ∀ j, j ≤ t →
    Realizes q L threshold (iterate F j c) K (n+j)

theorem realizes_downward (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) : Downward (Realizes q L threshold c) := by
  intro A B n hAB h
  exact ⟨h.1,fun i => coordinateMatch_downward (c.2 i) A B
    (actualLengths q L c.1.1.length n i) hAB (h.2 i)⟩

theorem common_window_downward (q : Nat → Nat) (L threshold : Nat)
    (F : Candidate → Candidate) (c : Candidate) (t : Nat) :
    Downward (CommonWindow q L threshold F c t) := by
  intro A B n hAB h j hj
  exact realizes_downward q L threshold (iterate F j c)
    A B (n+j) hAB (h j hj)

/-- The conditioned extractor retains the whole target condition at n+1.
Its SAME actual predecessor is greatest by the explicit rank inequality. -/
theorem conditioned_greatest_predecessor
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
        source.1.1 source.1.2 target.1.1 target.1.2 source.2 target.2 := by
  obtain ⟨pattern,center,hPattern,hCenter,p,hJoint⟩ :=
    conditioned_profile_joint_predecessor q L B threshold ha hLow
      R hDown target.1.1 target.1.2 target.2 hTarget
  let source : Candidate := ⟨(pattern,center),p⟩
  have hEdge : ActualEdge q L threshold source target :=
    conditioned_joint_forget q L threshold R pattern center
      target.1.1 target.1.2 p target.2 hJoint
  have hActual : ActualProfile q L threshold source :=
    joint_actual_profiles_source q L threshold pattern center
      target.1.1 target.1.2 p target.2 hEdge
  refine ⟨source,hPattern,hCenter,⟨hActual,?_⟩,hEdge,hJoint⟩
  intro b hb
  exact Nat.le_trans (hGreatest.2 b hb) (hRank source target hEdge)

/-- Every finite F-orbit segment of every greatest actual profile has one
cofinal simultaneous realization on consecutive ORIGINAL rows. -/
theorem greatest_actual_common_windows
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (F : Candidate → Candidate)
    (hPhysical : ∀ a b, ActualEdge q L threshold a b → F a = b)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a) :
    ∀ c, GreatestActual q L threshold c → ∀ t,
      Live (CommonWindow q L threshold F c t) := by
  obtain ⟨d,points,hd,hInjective,hRange,hPositive,hOutgoing,
      hRestricted,hEdges,hPeriods⟩ :=
    original_periodic_profile_family q L B threshold ha hLow F hPhysical hRank
  have hWindows : ∀ t, ∀ i : Fin d,
      Live (CommonWindow q L threshold F (points i) t) := by
    intro t
    induction t with
    | zero =>
        intro i K
        have hActual : ActualProfile q L threshold (points i) :=
          ((hRange (points i)).mp ⟨i,rfl⟩).1
        obtain ⟨n,hn,hControl,hFits⟩ := hActual K
        refine ⟨n,hn,?_⟩
        intro j hj
        have hzero : j=0 := by omega
        subst j
        change Realizes q L threshold (points i) K n
        exact ⟨hControl,hFits⟩
    | succ t ih =>
        intro i
        obtain ⟨iNext,hNext⟩ := hOutgoing i
        let R : Nat → Nat → Prop :=
          CommonWindow q L threshold F (F (points i)) t
        have hRDown : Downward R :=
          common_window_downward q L threshold F (F (points i)) t
        have hRLive : Live R := by
          change Live (CommonWindow q L threshold F (F (points i)) t)
          rw [hNext]
          exact ih iNext
        have hTargetGreatest :
            GreatestActual q L threshold (F (points i)) := by
          rw [hNext]
          exact (hRange (points iNext)).mp ⟨iNext,rfl⟩
        have hTarget : Profile
            (fun K n => R K n ∧ ActualControl q L threshold
              (F (points i)).1.1 (F (points i)).1.2 K n)
            (actualLengths q L (F (points i)).1.1.length)
            (F (points i)).2 := by
          intro K
          obtain ⟨n,hn,hWindow⟩ := hRLive K
          have hStart : Realizes q L threshold (F (points i)) K n := by
            have h := hWindow 0 (Nat.zero_le t)
            simpa only [iterate,Nat.add_zero] using h
          exact ⟨n,hn,⟨hWindow,hStart.1⟩,hStart.2⟩
        obtain ⟨source,hPattern,hCenter,hSourceGreatest,hEdge,hJoint⟩ :=
          conditioned_greatest_predecessor q L B threshold ha hLow hRank
            R hRDown (F (points i)) hTargetGreatest hTarget
        obtain ⟨k,hk⟩ := (hRange source).mpr hSourceGreatest
        have hki : k=i := hRestricted k i
          ((congrArg F hk).trans (hPhysical source (F (points i)) hEdge))
        have hSourceEq : source=points i :=
          hk.symm.trans (congrArg points hki)
        intro K
        obtain ⟨n,hn,hFuture,hSourceControl,hTargetControl,
            hSourceFits,hTargetFits⟩ := hJoint K
        have hSourceNow : Realizes q L threshold source K n :=
          ⟨hSourceControl,hSourceFits⟩
        have hNow : Realizes q L threshold (points i) K n := by
          simpa only [hSourceEq] using hSourceNow
        refine ⟨n,hn,?_⟩
        intro j hj
        cases j with
        | zero =>
            simpa only [iterate,Nat.add_zero] using hNow
        | succ j =>
            have hjt : j ≤ t := by omega
            have hLater : Realizes q L threshold
                (iterate F j (F (points i))) K ((n+1)+j) :=
              hFuture j hjt
            have hShift : iterate F j (F (points i)) =
                iterate F (j+1) (points i) := by
              calc
                iterate F j (F (points i)) =
                    iterate F (1+j) (points i) :=
                  (iterate_add F 1 j (points i)).symm
                _ = iterate F (j+1) (points i) :=
                  congrArg (fun s => iterate F s (points i)) (Nat.add_comm 1 j)
            have hTime : (n+1)+j=n+(j+1) := by omega
            simpa only [hShift,hTime] using hLater
  intro c hc t
  obtain ⟨i,hi⟩ := (hRange c).mpr hc
  simpa only [hi] using hWindows t i

/-- An explicit physical window: late start, common reserve, original
admissibility, exact reduced rows and true centers, and literal nextColumns/
nextWidth transitions at every edge of the SAME window. -/
theorem greatest_actual_common_window_witness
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
          FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) := by
  obtain ⟨n,hn,hWindow⟩ :=
    greatest_actual_common_windows q L B threshold ha hLow F hPhysical hRank
      c hc t (max T H)
  have hT : T ≤ n := Nat.le_trans (Nat.le_max_left T H) hn
  have hH : H ≤ max T H := Nat.le_max_right T H
  have hCommon : CommonWindow q L threshold F c t H n :=
    common_window_downward q L threshold F c t H (max T H) n hH hWindow
  refine ⟨n,hT,?_,?_⟩
  · intro j hj
    have hRuns :=
      reducedRuns_spec (halfWord (rows q L (n+j)) (fullWidth q L (n+j)))
    exact ⟨(original_row_bounds q L ha (n+j)).1,
      hRuns.1,hRuns.2,hCommon j hj⟩
  · intro j hj
    have hTime : n+(j+1)=(n+j)+1 := by omega
    rw [hTime]
    exact ⟨rfl,rfl⟩

/-- Preserve the complete finite periodic-family conclusion and append
common actual windows for every indexed profile and every finite duration. -/
theorem original_periodic_common_window_family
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
      (∀ i t, Live (CommonWindow q L threshold F (points i) t)) := by
  obtain ⟨n,points,hn,hInjective,hRange,hPositive,hOutgoing,
      hRestricted,hEdges,hPeriods⟩ :=
    original_periodic_profile_family q L B threshold ha hLow F hPhysical hRank
  refine ⟨n,points,hn,hInjective,hRange,hPositive,hOutgoing,
    hRestricted,hEdges,hPeriods,?_⟩
  intro i t
  exact greatest_actual_common_windows q L B threshold ha hLow F hPhysical hRank
    (points i) ((hRange (points i)).mp ⟨i,rfl⟩) t

#print axioms realizes_downward
#print axioms common_window_downward
#print axioms conditioned_greatest_predecessor
#print axioms greatest_actual_common_windows
#print axioms greatest_actual_common_window_witness
#print axioms original_periodic_common_window_family

end N152CarrySeparation.CarrySwitchOriginalCommonWindow
