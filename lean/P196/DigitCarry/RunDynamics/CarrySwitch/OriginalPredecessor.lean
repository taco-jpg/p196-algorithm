import P196.DigitCarry.RunDynamics.CarrySwitch.MaximalRuns

/-! Target-conditioned predecessor extraction for the original q/L orbit.
The same actual rows at n and n+1 retain both full controls and every reserve.
No normalized profile successor, rank inequality, or maximal predecessor is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalPredecessor
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Both profiles are realized together on successive ORIGINAL rows.
The reserve K applies simultaneously to all infinite coordinates on both sides. -/
def JointActualProfiles (q : Nat → Nat) (L threshold : Nat)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat) : Prop :=
  Live (fun K n =>
    ActualControl q L threshold sourcePattern sourceCenter K n ∧
    ActualControl q L threshold targetPattern targetCenter K (n+1) ∧
    (∀ i, coordinateMatch (sourceProfile i) K
      (actualLengths q L sourcePattern.length n i)) ∧
    (∀ i, coordinateMatch (targetProfile i) K
      (actualLengths q L targetPattern.length (n+1) i)))

/-- Forgetting the target condition retains a genuinely realized source profile. -/
theorem joint_actual_profiles_source
    (q : Nat → Nat) (L threshold : Nat)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : JointActualProfiles q L threshold sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) :
    Profile (ActualControl q L threshold sourcePattern sourceCenter)
      (actualLengths q L sourcePattern.length) sourceProfile := by
  intro K
  obtain ⟨n,hn,hSource,hTarget,hSourceFits,hTargetFits⟩ := h K
  exact ⟨n,hn,hSource,hSourceFits⟩

/- The next two local proofs are literal copies of the qualified private
helpers in CarrySwitchCofinalRuns 7a970561. They expose no new extraction
principle and invoke no compiler-private names. -/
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

/-- Every realized target profile has a jointly cofinal actual predecessor
profile under the SAME original admissibility and eventual low-switch bound.
The predecessor is not asserted maximal among all actual profiles. -/
theorem actual_profile_joint_predecessor
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (targetPattern targetCenter : List Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (hTarget : Profile (ActualControl q L threshold targetPattern targetCenter)
      (actualLengths q L targetPattern.length) targetProfile) :
    ∃ sourcePattern sourceCenter : List Nat,
      sourcePattern.length ≤ 78*(6*B+5)+1 ∧ sourceCenter.length ≤ 1 ∧
      ∃ sourceProfile : Fin sourcePattern.length → Option Nat,
        JointActualProfiles q L threshold sourcePattern sourceCenter
          targetPattern targetCenter sourceProfile targetProfile := by
  classical
  let D := 78*(6*B+5)+1
  let R : Nat → Nat → Prop := fun K n =>
    threshold+12 ≤ n ∧
    ActualControl q L threshold targetPattern targetCenter K (n+1) ∧
    ∀ i, coordinateMatch (targetProfile i) K
      (actualLengths q L targetPattern.length (n+1) i)
  have hDown : Downward R := by
    intro A B n hAB h
    exact ⟨h.1,h.2.1,fun i =>
      coordinateMatch_downward (targetProfile i) A B
        (actualLengths q L targetPattern.length (n+1) i) hAB (h.2.2 i)⟩
  have hLive : Live R := by
    intro K
    let H := max (K+1) (threshold+13)
    obtain ⟨t,ht,hControl,hFits⟩ := hTarget H
    have hKt : K+1 ≤ t :=
      Nat.le_trans (Nat.le_max_left (K+1) (threshold+13)) ht
    have hLate : threshold+13 ≤ t :=
      Nat.le_trans (Nat.le_max_right (K+1) (threshold+13)) ht
    have hKH : K ≤ H := by dsimp [H]; omega
    have hStep : t-1+1=t := by omega
    refine ⟨t-1,by omega,by omega,?_,?_⟩
    · simpa only [hStep] using hControl
    · intro i
      have hFit := coordinateMatch_downward (targetProfile i) K H
        (actualLengths q L targetPattern.length t i) hKH (hFits i)
      simpa only [hStep] using hFit
  have hRuns : ∀ K n, R K n →
      Reduced (actualRuns q L n) ∧
      expand (actualRuns q L n)=halfWord (rows q L n) (fullWidth q L n) ∧
      (actualRuns q L n).length ≤ D ∧
      ∀ a ∈ expand (actualRuns q L n), a ≤ 18 := by
    intro K n hR
    obtain ⟨rs,hReduced,hExpand,hLength,hLetters⟩ :=
      eventual_original_reduced_runs q L B threshold ha hLow n hR.1
    have hCanonical : actualRuns q L n=rs :=
      reducedRuns_eq (halfWord (rows q L n) (fullWidth q L n))
        rs hReduced hExpand
    rw [hCanonical]
    exact ⟨hReduced,hExpand,hLength,hLetters⟩
  let labels : Nat → List Nat := fun n => (actualRuns q L n).map Prod.fst
  obtain ⟨sourcePattern,hPatternMember,hPatternLive⟩ :=
    live_label_pattern 19 D R labels hDown hLive
      (fun K n hR => by
        simpa only [labels,List.length_map] using (hRuns K n hR).2.2.1)
      (fun K n hR a haMem => by
        have h := run_labels_bounded (actualRuns q L n)
          (hRuns K n hR).1 (hRuns K n hR).2.2.2 a haMem
        omega)
  let S : Nat → Nat → Prop := fun K n => R K n ∧ labels n=sourcePattern
  have hSDown : Downward S := by
    intro A B n hAB h
    exact ⟨hDown A B n hAB h.1,h.2⟩
  let centers : Nat → List Nat :=
    fun n => centerWord (rows q L n) (fullWidth q L n)
  have hCenters (n : Nat) :
      (centers n).length ≤ 1 ∧ ∀ a ∈ centers n, a ≤ 18 :=
    original_center_bounds (rows q L n) (fullWidth q L n)
      (original_row_bounds q L ha n).1
  obtain ⟨sourceCenter,hCenterMember,hCenterLive⟩ :=
    live_label_pattern 19 1 S centers hSDown hPatternLive
      (fun _ n _ => (hCenters n).1)
      (fun _ n _ a haMem => by have h := (hCenters n).2 a haMem; omega)
  let U : Nat → Nat → Prop :=
    fun K n => S K n ∧ centers n=sourceCenter
  have hUDown : Downward U := by
    intro A B n hAB h
    exact ⟨hSDown A B n hAB h.1,h.2⟩
  obtain ⟨sourceProfile,hJoint⟩ :=
    live_vector_profile sourcePattern.length U
      (actualLengths q L sourcePattern.length) hUDown hCenterLive
  obtain ⟨n0,hn0,⟨⟨hR0,hLabels0⟩,hCenter0⟩,hFits0⟩ := hJoint 0
  have hPatternBound : sourcePattern.length ≤ D := by
    have h := (hRuns 0 n0 hR0).2.2.1
    have he := congrArg List.length hLabels0
    simp only [labels,List.length_map] at he
    omega
  have hCenterBound : sourceCenter.length ≤ 1 := by
    have h := (hCenters n0).1
    rw [hCenter0] at h
    exact h
  refine ⟨sourcePattern,sourceCenter,hPatternBound,hCenterBound,sourceProfile,?_⟩
  intro K
  obtain ⟨n,hn,⟨⟨hR,hLabels⟩,hCenter⟩,hSourceFits⟩ := hJoint K
  refine ⟨n,hn,?_,hR.2.1,hSourceFits,hR.2.2⟩
  change threshold+12 ≤ n ∧ (actualRuns q L n).map Prod.fst=sourcePattern ∧
    centerWord (rows q L n) (fullWidth q L n)=sourceCenter
  exact ⟨hR.1,hLabels,hCenter⟩

/-- The target may in particular be a realized maximal profile.
Its full finite coordinates and true center are unchanged by extraction. -/
theorem maximal_profile_joint_predecessor
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (targetPattern targetCenter : List Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (hTarget : MaximalProfile (ActualControl q L threshold targetPattern targetCenter)
      (actualLengths q L targetPattern.length) targetProfile) :
    ∃ sourcePattern sourceCenter : List Nat,
      sourcePattern.length ≤ 78*(6*B+5)+1 ∧ sourceCenter.length ≤ 1 ∧
      ∃ sourceProfile : Fin sourcePattern.length → Option Nat,
        JointActualProfiles q L threshold sourcePattern sourceCenter
          targetPattern targetCenter sourceProfile targetProfile :=
  actual_profile_joint_predecessor q L B threshold ha hLow
    targetPattern targetCenter targetProfile hTarget.1

/-- A joint profile yields arbitrarily late literal one-step witnesses.
Both reduced encodings, every finite length, all reserves, both true centers,
and the original total row/width update are retained on the SAME n. -/
theorem joint_actual_profiles_witness
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (sourcePattern sourceCenter targetPattern targetCenter : List Nat)
    (sourceProfile : Fin sourcePattern.length → Option Nat)
    (targetProfile : Fin targetPattern.length → Option Nat)
    (h : JointActualProfiles q L threshold sourcePattern sourceCenter
      targetPattern targetCenter sourceProfile targetProfile) (T H : Nat) :
    ∃ n, T ≤ n ∧
      FoldedDecimal.Admissible (fullWidth q L n) (rows q L n) ∧
      FoldedDecimal.Admissible (fullWidth q L (n+1)) (rows q L (n+1)) ∧
      Reduced (actualRuns q L n) ∧
      expand (actualRuns q L n)=halfWord (rows q L n) (fullWidth q L n) ∧
      Reduced (actualRuns q L (n+1)) ∧
      expand (actualRuns q L (n+1))=
        halfWord (rows q L (n+1)) (fullWidth q L (n+1)) ∧
      ActualControl q L threshold sourcePattern sourceCenter H n ∧
      ActualControl q L threshold targetPattern targetCenter H (n+1) ∧
      (∀ i, coordinateMatch (sourceProfile i) H
        (actualLengths q L sourcePattern.length n i)) ∧
      (∀ i, coordinateMatch (targetProfile i) H
        (actualLengths q L targetPattern.length (n+1) i)) ∧
      rows q L (n+1)=FoldedDecimal.nextColumns (rows q L n) (fullWidth q L n) ∧
      fullWidth q L (n+1)=FoldedDecimal.nextWidth (rows q L n) (fullWidth q L n) := by
  obtain ⟨n,hn,hSource,hTarget,hSourceFits,hTargetFits⟩ := h (max T H)
  have hT : T ≤ n := Nat.le_trans (Nat.le_max_left T H) hn
  have hH : H ≤ max T H := Nat.le_max_right T H
  have hSourceRuns := reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))
  have hTargetRuns :=
    reducedRuns_spec (halfWord (rows q L (n+1)) (fullWidth q L (n+1)))
  refine ⟨n,hT,(original_row_bounds q L ha n).1,
    (original_row_bounds q L ha (n+1)).1,hSourceRuns.1,hSourceRuns.2,
    hTargetRuns.1,hTargetRuns.2,hSource,hTarget,?_,?_,rfl,rfl⟩
  · intro i
    exact coordinateMatch_downward (sourceProfile i) H (max T H)
      (actualLengths q L sourcePattern.length n i) hH (hSourceFits i)
  · intro i
    exact coordinateMatch_downward (targetProfile i) H (max T H)
      (actualLengths q L targetPattern.length (n+1) i) hH (hTargetFits i)

#print axioms joint_actual_profiles_source
#print axioms actual_profile_joint_predecessor
#print axioms maximal_profile_joint_predecessor
#print axioms joint_actual_profiles_witness
end N152CarrySeparation.CarrySwitchOriginalPredecessor
