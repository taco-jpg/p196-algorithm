import P196.DigitCarry.RunDynamics.CarrySwitch.CofinalRuns
import P196.DigitCarry.RunDynamics.CarrySwitch.CofinalMaximal

/-! Maximal cofinal profiles of the complete original row family.
The unique reduced encoding identifies every witness with one fixed
coordinate map. The explicit eventual low-switch bound is retained. -/
namespace N152CarrySeparation.CarrySwitchMaximalRuns
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalRuns
open N152CarrySeparation.CarrySwitchCofinalMaximal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable def reducedRuns (w : List Nat) : List Run :=
  Classical.choose (reduced_exists w)

theorem reducedRuns_spec (w : List Nat) :
    Reduced (reducedRuns w) ∧ expand (reducedRuns w)=w :=
  Classical.choose_spec (reduced_exists w)

/-- The chosen encoding agrees with every actual reduced witness. -/
theorem reducedRuns_eq (w : List Nat) (rs : List Run)
    (hr : Reduced rs) (he : expand rs=w) : reducedRuns w=rs := by
  have hs := reducedRuns_spec w
  exact reduced_unique (reducedRuns w) rs hs.1 hr (hs.2.trans he.symm)

noncomputable def actualRuns (q : Nat → Nat) (L n : Nat) : List Run :=
  reducedRuns (halfWord (rows q L n) (fullWidth q L n))

def ActualControl (q : Nat → Nat) (L threshold : Nat)
    (pattern center : List Nat) (_K n : Nat) : Prop :=
  threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
    centerWord (rows q L n) (fullWidth q L n)=center

noncomputable def actualLengths (q : Nat → Nat) (L d : Nat)
    (n : Nat) (i : Fin d) : Nat :=
  ((actualRuns q L n).getD i.val (0,0)).2

/-- A maximal infinite mask belongs to the entire actual row family with
one fixed label pattern and true center. Every compatible realized profile
has uniformly bounded finite coordinates and belongs to one finite list.
The same profile has arbitrarily late actual witnesses at every reserve. -/
theorem eventual_original_maximal_run_profile
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B) :
    ∃ pattern center : List Nat,
      pattern.length≤78*(6*B+5)+1 ∧ center.length≤1 ∧
      ∃ profile : Fin pattern.length → Option Nat,
        (∃ i, profile i=none) ∧
        MaximalProfile (ActualControl q L threshold pattern center)
          (actualLengths q L pattern.length) profile ∧
        (∃ bounds : Fin pattern.length → Nat,
          ∀ p, Profile (ActualControl q L threshold pattern center)
            (actualLengths q L pattern.length) p → Extends profile p →
            ∀ i a, p i=some a → a≤bounds i) ∧
        (∃ profiles : List (Fin pattern.length → Option Nat),
          ∀ p, Profile (ActualControl q L threshold pattern center)
            (actualLengths q L pattern.length) p → Extends profile p → p∈profiles) ∧
        ∀ T H, ∃ n, ∃ rs : List Run,
          T≤n ∧ threshold+12≤n ∧ Reduced rs ∧
          expand rs=halfWord (rows q L n) (fullWidth q L n) ∧
          rs.map Prod.fst=pattern ∧
          centerWord (rows q L n) (fullWidth q L n)=center ∧
          rs.length=pattern.length ∧
          ∀ i, coordinateMatch (profile i) H ((rs.getD i.val (0,0)).2) := by
  classical
  obtain ⟨pattern,center,hPattern,hCenter,p₀,hInfinite,hActual⟩ :=
    eventual_original_cofinal_run_profile q L B threshold ha hLow
  let R := ActualControl q L threshold pattern center
  let x := actualLengths q L pattern.length
  have hDown : Downward R := by
    intro A B n hAB h
    exact h
  have hInitial : Profile R x p₀ := by
    intro K
    obtain ⟨n,rs,hn,hLate,hReduced,hExpand,hLabels,hCenters,hLength,hFits⟩ :=
      hActual K K
    have hCanonical : actualRuns q L n=rs :=
      reducedRuns_eq (halfWord (rows q L n) (fullWidth q L n)) rs hReduced hExpand
    refine ⟨n,hn,?_,?_⟩
    · change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
        centerWord (rows q L n) (fullWidth q L n)=center
      exact ⟨hLate,by rw [hCanonical]; exact hLabels,hCenters⟩
    · intro i
      change coordinateMatch (p₀ i) K (((actualRuns q L n).getD i.val (0,0)).2)
      rw [hCanonical]
      exact hFits i
  obtain ⟨profile,hExtension,hMaximal⟩ :=
    extend_to_maximal_profile R x p₀ hInitial
  have hNewInfinite : ∃ i, profile i=none := by
    obtain ⟨i,hi⟩ := hInfinite
    exact ⟨i,hExtension i hi⟩
  have hBounds := maximal_profile_bounds R x profile hDown hMaximal
  have hProfiles := maximal_profiles_finite R x profile hDown hMaximal
  refine ⟨pattern,center,hPattern,hCenter,profile,hNewInfinite,hMaximal,
    hBounds,hProfiles,?_⟩
  intro T H
  obtain ⟨n,hn,hControl,hFits⟩ := hMaximal.1 (max T H)
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
    centerWord (rows q L n) (fullWidth q L n)=center at hControl
  have hT : T≤max T H := Nat.le_max_left T H
  have hH : H≤max T H := Nat.le_max_right T H
  have hEncoding := reducedRuns_spec
    (halfWord (rows q L n) (fullWidth q L n))
  have hLength : (actualRuns q L n).length=pattern.length := by
    have hh := congrArg List.length hControl.2.1
    simpa only [List.length_map] using hh
  refine ⟨n,actualRuns q L n,Nat.le_trans hT hn,hControl.1,
    hEncoding.1,hEncoding.2,hControl.2.1,hControl.2.2,hLength,?_⟩
  intro i
  exact coordinateMatch_downward (profile i) H (max T H) (x n i) hH (hFits i)

#print axioms reducedRuns_spec
#print axioms reducedRuns_eq
#print axioms eventual_original_maximal_run_profile
end N152CarrySeparation.CarrySwitchMaximalRuns
