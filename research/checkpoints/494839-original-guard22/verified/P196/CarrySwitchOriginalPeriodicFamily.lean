import P196.CarrySwitchMaximalCatalogue
import P196.CarrySwitchOriginalPredecessor
import P196.CarrySwitchOriginalGlobalRank
import P196.CarrySwitchGlobalRankTransport
import P196.OriginalArithmeticGuard.FinitePredecessorCoverage

/-!
Conditional periodicity of the exact greatest-rank ORIGINAL profile family.
The physical successor identification and rank inequality are explicit
hypotheses. The source constructs neither of them. The original q/L,
admissibility, threshold, eventual low-switch bound, full finite coordinates,
and true center remain unchanged. Periodicity concerns realized profiles,
not repetition of complete original rows. SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchOriginalPeriodicFamily

open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchMaximalCatalogue
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchOriginalGlobalRank
open N152CarrySeparation.CarrySwitchGlobalRankTransport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Control := List Nat × List Nat

/-- Exact reduced labels, true center, and every finite/infinite coordinate. -/
abbrev Candidate := Sigma (fun c : Control => Fin c.1.length → Option Nat)

def ActualProfile (q : Nat → Nat) (L threshold : Nat) (c : Candidate) : Prop :=
  Profile (ActualControl q L threshold c.1.1 c.1.2)
    (actualLengths q L c.1.1.length) c.2

def rank (c : Candidate) : Nat := infiniteRank c.1.1.length c.2

def GreatestActual (q : Nat → Nat) (L threshold : Nat) (c : Candidate) : Prop :=
  ActualProfile q L threshold c ∧
    ∀ b, ActualProfile q L threshold b → rank b ≤ rank c

/-- This is the existing jointly cofinal n/n+1 relation, without weakening. -/
def ActualEdge (q : Nat → Nat) (L threshold : Nat)
    (a b : Candidate) : Prop :=
  JointActualProfiles q L threshold a.1.1 a.1.2 b.1.1 b.1.2 a.2 b.2

/- These two local geometry proofs are literal copies of the qualified
CarrySwitchOriginalPredecessor helpers. No new geometry principle or
compiler-private reference is introduced. -/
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

/-- The extracted predecessor of a greatest target is itself greatest.
The accepted rank-transport theorem is used in the backward orientation:
its globally maximal argument is the physical target. -/
theorem greatest_actual_predecessor
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (hRank : ∀ a b, ActualEdge q L threshold a b → rank b ≤ rank a)
    (target : Candidate) (hTarget : GreatestActual q L threshold target) :
    ∃ source : Candidate,
      GreatestActual q L threshold source ∧
      ActualEdge q L threshold source target := by
  obtain ⟨pattern,center,hPattern,hCenter,p,hJoint⟩ :=
    actual_profile_joint_predecessor q L B threshold ha hLow
      target.1.1 target.1.2 target.2 hTarget.1
  let source : Candidate := ⟨(pattern,center),p⟩
  have hSource : ActualProfile q L threshold source :=
    joint_actual_profiles_source q L threshold pattern center
      target.1.1 target.1.2 p target.2 hJoint
  have hEdge : ActualEdge q L threshold source target := hJoint
  have hGlobal : ∀ (c : Control) (r : Fin c.1.length → Option Nat),
      Profile (ActualControl q L threshold c.1 c.2)
        (actualLengths q L c.1.length) r →
      infiniteRank c.1.length r ≤ infiniteRank target.1.1.length target.2 := by
    intro c r hr
    exact hTarget.2 ⟨c,r⟩ hr
  have hTransport := global_rank_transport
    (fun c : Control => c.1.length)
    (fun c => ActualControl q L threshold c.1 c.2)
    (fun c => actualLengths q L c.1.length)
    target.1 source.1 target.2 source.2
    hTarget.1 hGlobal hSource (hRank source target hEdge)
  refine ⟨source,⟨hSource,?_⟩,hEdge⟩
  intro c hc
  exact hTransport.2.2.2 c.1 c.2 hc

/-- One exact injective finite family contains ALL greatest original profiles.
Finite controls are derived from actual rows; they are not an extra caller
hypothesis. The local list indexing step adds no transition assumption. -/
theorem greatest_actual_family
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B) :
    ∃ n, ∃ points : Fin n → Candidate,
      (∀ i j, points i = points j → i = j) ∧
      ∀ c, (∃ i, points i = c) ↔ GreatestActual q L threshold c := by
  classical
  let controls : List Control :=
    (labelPatterns 19 (78*(6*B+5)+1)).flatMap
      (fun pattern => (labelPatterns 19 1).map (fun center => (pattern,center)))
  have hControls : ∀ c, ActualProfile q L threshold c → c.1 ∈ controls := by
    intro c hc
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
  have hDown : ∀ c : Control,
      Downward (ActualControl q L threshold c.1 c.2) := by
    intro c A B n hAB h
    exact h
  obtain ⟨all,hAll⟩ := exact_maximal_profile_catalogue controls
    (fun c : Control => c.1.length)
    (fun c => ActualControl q L threshold c.1 c.2)
    (fun c => actualLengths q L c.1.length) hDown
  let profiles : List Candidate :=
    all.filter (fun c => decide (GreatestActual q L threshold c))
  have hProfiles : ∀ c, c ∈ profiles ↔ GreatestActual q L threshold c := by
    intro c
    constructor
    · intro hc
      exact of_decide_eq_true (List.mem_filter.mp hc).2
    · intro hc
      have hMaximal : MaximalProfile
          (ActualControl q L threshold c.1.1 c.1.2)
          (actualLengths q L c.1.1.length) c.2 := by
        apply maximal_profile_of_rank_bound _ _ _ hc.1
        intro r hr
        exact hc.2 ⟨c.1,r⟩ hr
      exact List.mem_filter.mpr
        ⟨(hAll c).mpr ⟨hControls c hc.1,hMaximal⟩,decide_eq_true hc⟩
  have hIndex : ∀ xs : List Candidate,
      ∃ n, ∃ points : Fin n → Candidate,
        (∀ i j, points i = points j → i = j) ∧
        ∀ c, (∃ i, points i = c) ↔ c ∈ xs := by
    intro xs
    induction xs with
    | nil =>
        refine ⟨0,(fun i => Fin.elim0 i),?_,?_⟩
        · intro i
          exact Fin.elim0 i
        · intro c
          constructor
          · rintro ⟨i,hi⟩
            exact Fin.elim0 i
          · intro hc
            exact False.elim (List.not_mem_nil hc)
    | cons a xs ih =>
        obtain ⟨n,points,hInjective,hRange⟩ := ih
        by_cases haMem : a ∈ xs
        · refine ⟨n,points,hInjective,?_⟩
          intro c
          constructor
          · intro hc
            exact List.mem_cons_of_mem a ((hRange c).mp hc)
          · intro hc
            rcases List.mem_cons.mp hc with hca | hc
            · apply (hRange c).mpr
              simpa only [hca] using haMem
            · exact (hRange c).mpr hc
        · refine ⟨n+1,Fin.cases a points,?_,?_⟩
          · have hNew : ∀ i, a ≠ points i := by
              intro i hi
              exact haMem ((hRange a).mp ⟨i,hi.symm⟩)
            intro i j hij
            cases i using Fin.cases with
            | zero =>
                cases j using Fin.cases with
                | zero => rfl
                | succ j => exact False.elim (hNew j hij)
            | succ i =>
                cases j using Fin.cases with
                | zero => exact False.elim (hNew i hij.symm)
                | succ j => exact congrArg Fin.succ (hInjective i j hij)
          · intro c
            constructor
            · rintro ⟨i,hi⟩
              cases i using Fin.cases with
              | zero => exact List.mem_cons.mpr (Or.inl hi.symm)
              | succ i =>
                  exact List.mem_cons_of_mem a ((hRange c).mp ⟨i,hi⟩)
            · intro hc
              rcases List.mem_cons.mp hc with hca | hc
              · exact ⟨0,hca.symm⟩
              · obtain ⟨i,hi⟩ := (hRange c).mpr hc
                exact ⟨i.succ,hi⟩
  obtain ⟨n,points,hInjective,hRange⟩ := hIndex profiles
  exact ⟨n,points,hInjective,fun c => (hRange c).trans (hProfiles c)⟩

/-- Exact conditional original-profile assembly. Incoming coverage is
derived from actual predecessors. Outgoing closure, restricted injectivity,
and bounded positive periods are supplied by the existing finite theorem.
Every outgoing edge retains the original jointly cofinal n/n+1 relation. -/
theorem original_periodic_profile_family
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
      (∀ i, ∃ p, 0 < p ∧ p ≤ n ∧
        P196.OriginalArithmeticGuard.FinitePredecessorCoverage.iterate
          F p (points i) = points i) := by
  obtain ⟨n,points,hInjective,hRange⟩ :=
    greatest_actual_family q L B threshold ha hLow
  have hBack : ∀ j, ∃ i,
      F (points i) = points j ∧
      ActualEdge q L threshold (points i) (points j) := by
    intro j
    have hTarget : GreatestActual q L threshold (points j) :=
      (hRange (points j)).mp ⟨j,rfl⟩
    obtain ⟨source,hSource,hEdge⟩ :=
      greatest_actual_predecessor q L B threshold ha hLow hRank
        (points j) hTarget
    obtain ⟨i,hi⟩ := (hRange source).mpr hSource
    refine ⟨i,?_,?_⟩
    · exact (congrArg F hi).trans (hPhysical source (points j) hEdge)
    · simpa only [hi] using hEdge
  have hCover : ∀ j, ∃ i, F (points i) = points j := by
    intro j
    obtain ⟨i,hi,hEdge⟩ := hBack j
    exact ⟨i,hi⟩
  obtain ⟨hOutgoing,hRestricted,hPeriods⟩ :=
    P196.OriginalArithmeticGuard.FinitePredecessorCoverage.finite_predecessor_coverage
      points F hInjective hCover
  have hEdges : ∀ i, ActualEdge q L threshold (points i) (F (points i)) := by
    intro i
    obtain ⟨j,hj⟩ := hOutgoing i
    obtain ⟨k,hk,hEdge⟩ := hBack j
    have hki : k = i := hRestricted k i (hk.trans hj.symm)
    subst k
    simpa only [hj] using hEdge
  obtain ⟨pattern,center,hDimension,p,hInfinite,hMaximal,hBound,hGlobal⟩ :=
    eventual_original_global_rank_profile q L B threshold ha hLow
  let selected : Candidate := ⟨(pattern,center),p⟩
  have hSelected : GreatestActual q L threshold selected := by
    refine ⟨hMaximal.1,?_⟩
    intro c hc
    exact hGlobal c.1.1 c.1.2 c.2 hc
  have hPositive : 0 < rank selected :=
    (infiniteRank_positive_iff pattern.length p).mpr hInfinite
  obtain ⟨j,hj⟩ := (hRange selected).mpr hSelected
  have hn : 0 < n := by
    have hjn := j.isLt
    omega
  refine ⟨n,points,hn,hInjective,hRange,?_,hOutgoing,hRestricted,hEdges,hPeriods⟩
  intro i
  have hi : GreatestActual q L threshold (points i) :=
    (hRange (points i)).mp ⟨i,rfl⟩
  exact Nat.lt_of_lt_of_le hPositive (hi.2 selected hSelected.1)

#print axioms greatest_actual_predecessor
#print axioms greatest_actual_family
#print axioms original_periodic_profile_family

end N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
