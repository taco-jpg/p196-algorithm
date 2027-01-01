import P196.CarrySwitchOriginalPeriodicFamily

/-!
A finite catalogue of controls for every original ActualProfile under the
original admissibility and eventual low-switch hypotheses. The catalogue
bounds reduced labels and the true center; it places no bound on finite
profile tag values. No maximality, rank, return, or future-orbit premise
is added. SOURCE_ONLY_NOT_COMPILED.

The two private geometry adapters below are literal copies from qualified
CarrySwitchOriginalPeriodicFamily source485b2f3a. The membership proof is
its local hControls argument from greatest_actual_family, exposed here
without the surrounding maximal-profile extraction. No compiler-private
declaration is imported.
-/
namespace N152CarrySeparation.CarrySwitchOriginalActualProfileControls

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalGlobalRank
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The existing finite list of bounded original label patterns and centers.
Finite profile coordinates are not entries of this control catalogue. -/
def actualProfileControls (B : Nat) : List Control :=
  (labelPatterns 19 (78*(6*B+5)+1)).flatMap
    (fun pattern => (labelPatterns 19 1).map (fun center => (pattern,center)))

/- Literal local copies of the two qualified geometry adapters. -/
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

/-- Every arbitrary original actual profile belongs to the same explicit
finite control list. The original q/L, labels and true center are retained. -/
theorem actual_profile_control_mem
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    c.1 ∈ actualProfileControls B := by
  classical
  unfold actualProfileControls
  have hDimension := actual_profile_dimension_bound q L B threshold ha hLow
    c.1.1 c.1.2 c.2 hc
  obtain ⟨n,hn,hControl,hFits⟩ := hc 0
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=c.1.1 ∧
    centerWord (rows q L n) (fullWidth q L n)=c.1.2 at hControl
  obtain ⟨rs,hReduced,hExpand,hLength,hLetters⟩ :=
    eventual_original_reduced_runs q L B threshold ha hLow n hControl.1
  have hCanonical : actualRuns q L n=rs :=
    reducedRuns_eq (halfWord (rows q L n) (fullWidth q L n))
      rs hReduced hExpand
  have hLabels : rs.map Prod.fst=c.1.1 := by
    rw [← hCanonical]
    exact hControl.2.1
  have hPattern : c.1.1 ∈ labelPatterns 19 (78*(6*B+5)+1) := by
    apply mem_labelPatterns 19 (78*(6*B+5)+1) c.1.1 hDimension
    intro a haMem
    rw [← hLabels] at haMem
    have hBound := run_labels_bounded rs hReduced hLetters a haMem
    omega
  have hCenterBounds := original_center_bounds
    (rows q L n) (fullWidth q L n) (original_row_bounds q L ha n).1
  have hCenter : c.1.2 ∈ labelPatterns 19 1 := by
    rw [← hControl.2.2]
    apply mem_labelPatterns 19 1 _ hCenterBounds.1
    intro a haMem
    have hBound := hCenterBounds.2 a haMem
    omega
  exact List.mem_flatMap.mpr
    ⟨c.1.1,hPattern,List.mem_map.mpr ⟨c.1.2,hCenter,rfl⟩⟩

/-- One finite list contains the control of every original actual profile.
This universal membership supplies the explicit finite-control premise
for any sequence whose terms already have original ActualProfile witnesses. -/
theorem actual_profiles_finite_controls
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∃ controls : List Control,
      ∀ c : Candidate, ActualProfile q L threshold c → c.1 ∈ controls := by
  exact ⟨actualProfileControls B,
    fun c hc => actual_profile_control_mem q L B threshold ha hLow c hc⟩

#print axioms actual_profile_control_mem
#print axioms actual_profiles_finite_controls

end N152CarrySeparation.CarrySwitchOriginalActualProfileControls
