import P196.CarrySwitchMaximalRuns
import P196.CarrySwitchGlobalRank

/-! Global infinite-rank selection for the SAME original actual row family.
Every competing label pattern, true center, and dependent profile is compared.
The original admissibility and eventual low-switch bound remain explicit.
Existing actual-profile witness transport can be applied to the returned
Profile; it is not reproved here. SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalGlobalRank
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchGlobalRank
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The existing eventual run bound controls the dimension of EVERY realized
actual profile, not only the pattern initially chosen by cofinal selection. -/
theorem actual_profile_dimension_bound
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (pattern center : List Nat) (p : Fin pattern.length → Option Nat)
    (hp : Profile (ActualControl q L threshold pattern center)
      (actualLengths q L pattern.length) p) :
    pattern.length ≤ 78*(6*B+5)+1 := by
  obtain ⟨n,hn,hControl,hFits⟩ := hp 0
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
    centerWord (rows q L n) (fullWidth q L n)=center at hControl
  obtain ⟨rs,hReduced,hExpand,hLength,hAlphabet⟩ :=
    eventual_original_reduced_runs q L B threshold ha hLow n hControl.1
  have hCanonical : actualRuns q L n=rs :=
    reducedRuns_eq (halfWord (rows q L n) (fullWidth q L n))
      rs hReduced hExpand
  have hLabels : rs.map Prod.fst=pattern := by
    rw [← hCanonical]
    exact hControl.2.1
  have hSameLength : rs.length=pattern.length := by
    have hh := congrArg List.length hLabels
    simpa only [List.length_map] using hh
  rw [← hSameLength]
  exact hLength

/-- A realized original profile with a nonempty infinite mask attains the
global maximum rank over ALL actual patterns and true centers. Its own mask
is also inclusion-maximal. No actual source-entry or cycle follows here. -/
theorem eventual_original_global_rank_profile
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B) :
    ∃ pattern center : List Nat,
      pattern.length≤78*(6*B+5)+1 ∧
      ∃ p : Fin pattern.length → Option Nat,
        (∃ i, p i=none) ∧
        MaximalProfile (ActualControl q L threshold pattern center)
          (actualLengths q L pattern.length) p ∧
        infiniteRank pattern.length p≤78*(6*B+5)+1 ∧
        ∀ otherPattern otherCenter : List Nat,
          ∀ r : Fin otherPattern.length → Option Nat,
            Profile (ActualControl q L threshold otherPattern otherCenter)
              (actualLengths q L otherPattern.length) r →
            infiniteRank otherPattern.length r≤infiniteRank pattern.length p := by
  obtain ⟨pattern₀,center₀,hPattern₀,hCenter₀,p₀,hInfinite₀,hMaximal₀,
      hBounds₀,hProfiles₀,hActual₀⟩ :=
    eventual_original_maximal_run_profile q L B threshold ha hLow
  let dim : (List Nat × List Nat) → Nat := fun a => a.1.length
  let R : (List Nat × List Nat) → Nat → Nat → Prop :=
    fun a => ActualControl q L threshold a.1 a.2
  let x : (a : List Nat × List Nat) → Nat → Fin (dim a) → Nat :=
    fun a => actualLengths q L a.1.length
  have hNonempty : ∃ a, ∃ p : Fin (dim a) → Option Nat,
      Profile (R a) (x a) p := by
    exact ⟨(pattern₀,center₀),p₀,hMaximal₀.1⟩
  have hBound : ∀ a (p : Fin (dim a) → Option Nat),
      Profile (R a) (x a) p → infiniteRank (dim a) p≤78*(6*B+5)+1 := by
    intro a p hp
    exact Nat.le_trans (infiniteRank_le_dimension (dim a) p)
      (actual_profile_dimension_bound q L B threshold ha hLow a.1 a.2 p hp)
  obtain ⟨a,p,hMaximal,hGlobal⟩ :=
    exists_global_maximal_profile dim R x (78*(6*B+5)+1) hNonempty hBound
  have hPositive : 0 < infiniteRank (dim a) p := by
    have hInitial : 0 < infiniteRank pattern₀.length p₀ :=
      (infiniteRank_positive_iff pattern₀.length p₀).mpr hInfinite₀
    have hCompare := hGlobal (pattern₀,center₀) p₀ hMaximal₀.1
    exact Nat.lt_of_lt_of_le hInitial hCompare
  have hDimension : a.1.length≤78*(6*B+5)+1 :=
    actual_profile_dimension_bound q L B threshold ha hLow a.1 a.2 p hMaximal.1
  refine ⟨a.1,a.2,hDimension,p,
    (infiniteRank_positive_iff (dim a) p).mp hPositive,
    hMaximal,hBound a p hMaximal.1,?_⟩
  intro otherPattern otherCenter r hr
  exact hGlobal (otherPattern,otherCenter) r hr

#print axioms actual_profile_dimension_bound
#print axioms eventual_original_global_rank_profile
end N152CarrySeparation.CarrySwitchOriginalGlobalRank
