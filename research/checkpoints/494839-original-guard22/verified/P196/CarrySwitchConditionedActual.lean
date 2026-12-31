import P196.CarrySwitchOriginalPredecessor

/-! Arbitrary downward conditions retained by full original-row profile selection.
This extends the admitted target-conditioned predecessor interface without
assuming any physical profile successor, rank inequality or periodicity.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchConditionedActual
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- The two following private geometry proofs are literal credited copies from
the qualified CarrySwitchOriginalPredecessor6805bda4, which in turn credits
CarrySwitchCofinalRuns7a970561. No compiler-private identifier is imported. -/
private theorem run_labels_bounded (rs : List Run) (hr : Reduced rs)
    (hLetters : ∀ a ∈ expand rs, a ≤ 18) :
    ∀ a ∈ rs.map Prod.fst, a ≤ 18 := by
  induction rs with
  | nil => intro a ha; exact False.elim (List.not_mem_nil ha)
  | cons r rs ih =>
      rcases r with ⟨a,m⟩
      have hm : 0 < m := hr.1
      have ha : a ≤ 18 := by
        apply hLetters a
        cases m with
        | zero => omega
        | succ m =>
            change a ∈ List.replicate (m+1) a ++ expand rs
            rw [List.replicate_succ,List.cons_append]
            exact List.mem_cons_self
      have hTail : ∀ b ∈ expand rs, b ≤ 18 :=
        fun b hb => hLetters b (List.mem_append_right _ hb)
      have hIH := ih hr.2.2 hTail
      intro b hb
      simp only [List.map_cons,List.mem_cons] at hb
      rcases hb with hba | hb
      · subst b
        exact ha
      · exact hIH b hb

private theorem original_center_bounds (q : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L q) :
    (centerWord q L).length ≤ 1 ∧ ∀ a ∈ centerWord q L, a ≤ 18 := by
  have hL : 0 < L := ha.1
  unfold centerWord
  split
  · constructor
    · simp
    · intro a h
      exact False.elim (List.not_mem_nil h)
  · constructor
    · simp
    · intro a h
      have he : a = q (L/2) := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using h
      rw [he]
      exact ha.2.2.1 (L/2) (by omega)


/-- Every downward cofinally live condition has a full actual run profile
on the SAME original times retaining that condition at every reserve.
Both the exact label pattern and the true center are fixed. -/
theorem conditioned_actual_profile
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (R : Nat → Nat → Prop) (hDown : Downward R) (hLive : Live R) :
    ∃ pattern center : List Nat,
      pattern.length ≤ 78*(6*B+5)+1 ∧ center.length ≤ 1 ∧
      ∃ profile : Fin pattern.length → Option Nat,
        Profile (fun K n => R K n ∧ ActualControl q L threshold pattern center K n)
          (actualLengths q L pattern.length) profile := by
  classical
  let D := 78*(6*B+5)+1
  let S : Nat → Nat → Prop := fun K n => R K n ∧ threshold+12 ≤ n
  have hSDown : Downward S := by
    intro A B n hAB h
    exact ⟨hDown A B n hAB h.1,h.2⟩
  have hSLive : Live S := by
    intro K
    obtain ⟨n,hn,hR⟩ := hLive (max K (threshold+12))
    exact ⟨n,Nat.le_trans (Nat.le_max_left K (threshold+12)) hn,
      hDown K (max K (threshold+12)) n (Nat.le_max_left K (threshold+12)) hR,
      Nat.le_trans (Nat.le_max_right K (threshold+12)) hn⟩
  have hRuns : ∀ K n, S K n →
      Reduced (actualRuns q L n) ∧
      expand (actualRuns q L n)=halfWord (rows q L n) (fullWidth q L n) ∧
      (actualRuns q L n).length ≤ D ∧
      ∀ a ∈ expand (actualRuns q L n), a ≤ 18 := by
    intro K n hS
    obtain ⟨rs,hReduced,hExpand,hLength,hLetters⟩ :=
      eventual_original_reduced_runs q L B threshold ha hLow n hS.2
    have hCanonical : actualRuns q L n=rs :=
      reducedRuns_eq (halfWord (rows q L n) (fullWidth q L n))
        rs hReduced hExpand
    rw [hCanonical]
    exact ⟨hReduced,hExpand,hLength,hLetters⟩
  let labels : Nat → List Nat := fun n => (actualRuns q L n).map Prod.fst
  obtain ⟨pattern,hPatternMember,hPatternLive⟩ :=
    live_label_pattern 19 D S labels hSDown hSLive
      (fun K n hS => by
        simpa only [labels,List.length_map] using (hRuns K n hS).2.2.1)
      (fun K n hS a haMem => by
        have h := run_labels_bounded (actualRuns q L n)
          (hRuns K n hS).1 (hRuns K n hS).2.2.2 a haMem
        omega)
  let U : Nat → Nat → Prop := fun K n => S K n ∧ labels n=pattern
  have hUDown : Downward U := by
    intro A B n hAB h
    exact ⟨hSDown A B n hAB h.1,h.2⟩
  let centers : Nat → List Nat :=
    fun n => centerWord (rows q L n) (fullWidth q L n)
  have hCenters (n : Nat) :
      (centers n).length ≤ 1 ∧ ∀ a ∈ centers n, a ≤ 18 :=
    original_center_bounds (rows q L n) (fullWidth q L n)
      (original_row_bounds q L ha n).1
  obtain ⟨center,hCenterMember,hCenterLive⟩ :=
    live_label_pattern 19 1 U centers hUDown hPatternLive
      (fun _ n _ => (hCenters n).1)
      (fun _ n _ a haMem => by have h := (hCenters n).2 a haMem; omega)
  let V : Nat → Nat → Prop := fun K n => U K n ∧ centers n=center
  have hVDown : Downward V := by
    intro A B n hAB h
    exact ⟨hUDown A B n hAB h.1,h.2⟩
  obtain ⟨profile,hJoint⟩ :=
    live_vector_profile pattern.length V
      (actualLengths q L pattern.length) hVDown hCenterLive
  obtain ⟨n0,hn0,⟨⟨hS0,hLabels0⟩,hCenter0⟩,hFits0⟩ := hJoint 0
  have hPatternBound : pattern.length ≤ D := by
    have h := (hRuns 0 n0 hS0).2.2.1
    have he := congrArg List.length hLabels0
    simp only [labels,List.length_map] at he
    omega
  have hCenterBound : center.length ≤ 1 := by
    have h := (hCenters n0).1
    rw [hCenter0] at h
    exact h
  refine ⟨pattern,center,hPatternBound,hCenterBound,profile,?_⟩
  intro K
  obtain ⟨n,hn,⟨⟨hS,hLabels⟩,hCenter⟩,hFits⟩ := hJoint K
  refine ⟨n,hn,⟨hS.1,?_⟩,hFits⟩
  change threshold+12 ≤ n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
    centerWord (rows q L n) (fullWidth q L n)=center
  exact ⟨hS.2,hLabels,hCenter⟩

/-- The external condition is retained at the target time n+1, simultaneously
with both complete controls and both full coordinate profiles. -/
def ConditionedJointActualProfiles (q : Nat → Nat) (L threshold : Nat)
    (R : Nat → Nat → Prop)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat) : Prop :=
  Live (fun K n =>
    R K (n+1) ∧
    ActualControl q L threshold sourcePattern sourceCenter K n ∧
    ActualControl q L threshold targetPattern targetCenter K (n+1) ∧
    (∀ i, coordinateMatch (sourceProfile i) K
      (actualLengths q L sourcePattern.length n i)) ∧
    (∀ i, coordinateMatch (targetProfile i) K
      (actualLengths q L targetPattern.length (n+1) i)))

/-- Target-conditioned predecessor extraction retains every additional
downward condition already imposed on the target time. -/
theorem conditioned_profile_joint_predecessor
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (R : Nat → Nat → Prop) (hDown : Downward R)
    (targetPattern targetCenter : List Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (hTarget : Profile
      (fun K n => R K n ∧ ActualControl q L threshold targetPattern targetCenter K n)
      (actualLengths q L targetPattern.length) targetProfile) :
    ∃ sourcePattern sourceCenter : List Nat,
      sourcePattern.length ≤ 78*(6*B+5)+1 ∧ sourceCenter.length ≤ 1 ∧
      ∃ sourceProfile : Fin sourcePattern.length → Option Nat,
        ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter
          targetPattern targetCenter sourceProfile targetProfile := by
  let W : Nat → Nat → Prop := fun K n =>
    R K (n+1) ∧
    ActualControl q L threshold targetPattern targetCenter K (n+1) ∧
    ∀ i, coordinateMatch (targetProfile i) K
      (actualLengths q L targetPattern.length (n+1) i)
  have hWDown : Downward W := by
    intro A B n hAB h
    exact ⟨hDown A B (n+1) hAB h.1,h.2.1,fun i =>
      coordinateMatch_downward (targetProfile i) A B
        (actualLengths q L targetPattern.length (n+1) i) hAB (h.2.2 i)⟩
  have hWLive : Live W := by
    intro K
    obtain ⟨t,ht,⟨hR,hControl⟩,hFits⟩ := hTarget (K+1)
    have hStep : t-1+1=t := by omega
    refine ⟨t-1,by omega,?_,?_,?_⟩
    · have hRK := hDown K (K+1) t (by omega) hR
      simpa only [hStep] using hRK
    · simpa only [hStep] using hControl
    · intro i
      have hFit := coordinateMatch_downward (targetProfile i) K (K+1)
        (actualLengths q L targetPattern.length t i) (by omega) (hFits i)
      simpa only [hStep] using hFit
  obtain ⟨sourcePattern,sourceCenter,hPattern,hCenter,sourceProfile,hSource⟩ :=
    conditioned_actual_profile q L B threshold ha hLow W hWDown hWLive
  refine ⟨sourcePattern,sourceCenter,hPattern,hCenter,sourceProfile,?_⟩
  intro K
  obtain ⟨n,hn,⟨hW,hControl⟩,hFits⟩ := hSource K
  exact ⟨n,hn,hW.1,hControl,hW.2.1,hFits,hW.2.2⟩

/-- Forgetting only the external condition recovers the qualified original
joint-profile interface with no change to its actual-row witnesses. -/
theorem conditioned_joint_forget
    (q : Nat → Nat) (L threshold : Nat) (R : Nat → Nat → Prop)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) :
    JointActualProfiles q L threshold sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile := by
  intro K
  obtain ⟨n,hn,hR,hSource,hTarget,hSourceFits,hTargetFits⟩ := h K
  exact ⟨n,hn,hSource,hTarget,hSourceFits,hTargetFits⟩

/-- The extracted predecessor remains cofinally realized together with
the shifted external condition, ready for another conditional extraction. -/
theorem conditioned_joint_source_profile
    (q : Nat → Nat) (L threshold : Nat) (R : Nat → Nat → Prop)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : ConditionedJointActualProfiles q L threshold R sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) :
    Profile
      (fun K n => R K (n+1) ∧ ActualControl q L threshold sourcePattern sourceCenter K n)
      (actualLengths q L sourcePattern.length) sourceProfile := by
  intro K
  obtain ⟨n,hn,hR,hSource,hTarget,hSourceFits,hTargetFits⟩ := h K
  exact ⟨n,hn,⟨hR,hSource⟩,hSourceFits⟩

#print axioms conditioned_actual_profile
#print axioms conditioned_profile_joint_predecessor
#print axioms conditioned_joint_forget
#print axioms conditioned_joint_source_profile
end N152CarrySeparation.CarrySwitchConditionedActual
