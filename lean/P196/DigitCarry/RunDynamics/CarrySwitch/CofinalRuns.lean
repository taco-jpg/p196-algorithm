import P196.DigitCarry.RunDynamics.CarrySwitch.OriginalRowRuns
import P196.DigitCarry.RunDynamics.CarrySwitch.CofinalProfiles

/-! A joint cofinal finite/infinite run-length profile for the SAME original
rows under the explicit eventual low-switch bound. No cycle is asserted. -/
namespace N152CarrySeparation.CarrySwitchCofinalRuns
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

private theorem finite_coordinate_bound (d : Nat) (f : Fin d → Nat) :
    ∃ B, ∀ i, f i ≤ B := by
  induction d with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ d ih =>
      obtain ⟨B,hB⟩ := ih (fun i => f i.succ)
      refine ⟨max (f 0) B,?_⟩
      intro i
      exact Fin.cases (Nat.le_max_left (f 0) B)
        (fun j => Nat.le_trans (hB j) (Nat.le_max_right (f 0) B)) i

private theorem expand_length_le_getD (rs : List Run) (B : Nat)
    (h : ∀ i, i < rs.length → (rs.getD i (0,0)).2 ≤ B) :
    (expand rs).length ≤ rs.length * B := by
  induction rs with
  | nil => simp [expand]
  | cons r rs ih =>
      rcases r with ⟨a,m⟩
      have hm := h 0 (by simp)
      change m ≤ B at hm
      have ht : ∀ i, i < rs.length → (rs.getD i (0,0)).2 ≤ B := by
        intro i hi
        have hh := h (i+1) (by
          simpa only [List.length_cons] using (Nat.succ_lt_succ hi))
        simpa only [List.getD_cons_succ] using hh
      have hTail := ih ht
      simp only [expand,List.length_append,List.length_replicate,List.length_cons,
        Nat.succ_mul]
      omega

/-- One actual label pattern, true center and nontrivial finite/infinite
length profile recur jointly beyond every time and length threshold.
The actual uniform low-switch bound remains a hypothesis. -/
theorem eventual_original_cofinal_run_profile
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∃ pattern center : List Nat,
      pattern.length ≤ 78 * (6 * B + 5) + 1 ∧ center.length ≤ 1 ∧
      ∃ profile : Fin pattern.length → Option Nat,
        (∃ i, profile i = none) ∧
        ∀ T H, ∃ n, ∃ rs : List Run,
          T ≤ n ∧ threshold + 12 ≤ n ∧ Reduced rs ∧
          expand rs = halfWord (rows q L n) (fullWidth q L n) ∧
          rs.map Prod.fst = pattern ∧
          centerWord (rows q L n) (fullWidth q L n) = center ∧
          rs.length = pattern.length ∧
          ∀ i, coordinateMatch (profile i) H ((rs.getD i.val (0,0)).2) := by
  classical
  let R := 78 * (6 * B + 5) + 1
  let shift : Nat → Nat := fun t => threshold + 12 + t
  have hExists (t : Nat) :
      ∃ rs : List Run, Reduced rs ∧
        expand rs = halfWord (rows q L (shift t)) (fullWidth q L (shift t)) ∧
        rs.length ≤ R ∧ ∀ a ∈ expand rs, a ≤ 18 :=
    eventual_original_reduced_runs q L B threshold ha hLow (shift t) (by
      dsimp [shift]
      omega)
  let runs : Nat → List Run := fun t => Classical.choose (hExists t)
  have hRuns (t : Nat) :
      Reduced (runs t) ∧
        expand (runs t) =
          halfWord (rows q L (shift t)) (fullWidth q L (shift t)) ∧
        (runs t).length ≤ R ∧ ∀ a ∈ expand (runs t), a ≤ 18 :=
    Classical.choose_spec (hExists t)
  let labels : Nat → List Nat := fun t => (runs t).map Prod.fst
  have hLabelBounds (t : Nat) : ∀ a ∈ labels t, a < 19 := by
    intro a haMem
    have h := run_labels_bounded (runs t) (hRuns t).1 (hRuns t).2.2.2 a haMem
    omega
  obtain ⟨pattern,hPattern,hPatternLive⟩ := live_label_pattern 19 R
    (fun _ _ => True) labels
    (fun _ _ _ _ _ => True.intro)
    (fun K => ⟨K,Nat.le_refl K,True.intro⟩)
    (fun _ t _ => by simpa only [labels,List.length_map] using (hRuns t).2.2.1)
    (fun _ t _ => hLabelBounds t)
  have hLabelsLive : Live (fun _ t => labels t = pattern) := by
    intro K
    obtain ⟨t,ht,_,he⟩ := hPatternLive K
    exact ⟨t,ht,he⟩
  let centers : Nat → List Nat := fun t =>
    centerWord (rows q L (shift t)) (fullWidth q L (shift t))
  have hCenterBounds (t : Nat) :
      (centers t).length ≤ 1 ∧ ∀ a ∈ centers t, a ≤ 18 :=
    original_center_bounds (rows q L (shift t)) (fullWidth q L (shift t))
      (original_row_bounds q L ha (shift t)).1
  obtain ⟨center,hCenter,hCenterLive⟩ := live_label_pattern 19 1
    (fun _ t => labels t = pattern) centers
    (fun _ _ _ _ h => h) hLabelsLive
    (fun _ t _ => (hCenterBounds t).1)
    (fun _ t _ a haMem => by have h := (hCenterBounds t).2 a haMem; omega)
  let x : Nat → Fin pattern.length → Nat :=
    fun t i => ((runs t).getD i.val (0,0)).2
  obtain ⟨profile,hProfile⟩ := live_vector_profile pattern.length
    (fun _ t => labels t = pattern ∧ centers t = center) x
    (fun _ _ _ _ h => h) hCenterLive
  have hActual : ∀ T H, ∃ n, ∃ rs : List Run,
      T ≤ n ∧ threshold + 12 ≤ n ∧ Reduced rs ∧
      expand rs = halfWord (rows q L n) (fullWidth q L n) ∧
      rs.map Prod.fst = pattern ∧
      centerWord (rows q L n) (fullWidth q L n) = center ∧
      rs.length = pattern.length ∧
      ∀ i, coordinateMatch (profile i) H ((rs.getD i.val (0,0)).2) := by
    intro T H
    obtain ⟨t,ht,hControl,hLengths⟩ := hProfile (max T H)
    have hT : T ≤ max T H := Nat.le_max_left T H
    have hH : H ≤ max T H := Nat.le_max_right T H
    have hLen : (runs t).length = pattern.length := by
      have hh := congrArg List.length hControl.1
      simpa only [labels,List.length_map] using hh
    refine ⟨shift t,runs t,?_,?_,(hRuns t).1,(hRuns t).2.1,
      hControl.1,hControl.2,hLen,?_⟩
    · dsimp [shift]
      omega
    · dsimp [shift]
      omega
    · intro i
      exact coordinateMatch_downward (profile i) H (max T H) (x t i) hH
        (hLengths i)
  have hInfinite : ∃ i, profile i = none := by
    apply Classical.byContradiction
    intro hNone
    obtain ⟨M,hM⟩ := finite_coordinate_bound pattern.length
      (fun i => (profile i).getD 0)
    obtain ⟨n,rs,hn,hLate,hReduced,hExpand,hLabels,hCenters,hLength,hFits⟩ :=
      hActual (8*(pattern.length*M)+8) 0
    have hGet : ∀ i, i < rs.length → (rs.getD i (0,0)).2 ≤ M := by
      intro i hi
      let j : Fin pattern.length := ⟨i,by omega⟩
      have hFit := hFits j
      cases ho : profile j with
      | none => exact False.elim (hNone ⟨j,ho⟩)
      | some a =>
          have hEq : (rs.getD i (0,0)).2 = a := by
            simpa only [ho,coordinateMatch] using hFit
          have hBound : a ≤ M := by
            simpa only [ho,Option.getD] using hM j
          rw [hEq]
          exact hBound
    have hSize := expand_length_le_getD rs M hGet
    have hWordSize :
        (halfWord (rows q L n) (fullWidth q L n)).length = fullWidth q L n / 2 := by
      simp [halfWord,coefficientWord]
    rw [hExpand,hWordSize,hLength] at hSize
    have hPositiveWidth : 0 < L := ha.1
    have hWidth := DecimalWidthGrowth.width_lower_bound q L n ha
    change n + 4*L ≤ 4*(fullWidth q L n)+4 at hWidth
    omega
  obtain ⟨t0,ht0,hControl0,hLengths0⟩ := hProfile 0
  have hPatternBound : pattern.length ≤ R := by
    have hLen := congrArg List.length hControl0.1
    simp only [labels,List.length_map] at hLen
    have h := (hRuns t0).2.2.1
    omega
  have hCenterBound : center.length ≤ 1 := by
    have h := (hCenterBounds t0).1
    rw [hControl0.2] at h
    exact h
  exact ⟨pattern,center,hPatternBound,hCenterBound,profile,hInfinite,hActual⟩

#print axioms eventual_original_cofinal_run_profile
end N152CarrySeparation.CarrySwitchCofinalRuns
