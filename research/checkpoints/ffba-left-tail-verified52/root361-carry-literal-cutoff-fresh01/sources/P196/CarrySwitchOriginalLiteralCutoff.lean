import P196.CarrySwitchMaximalRuns
import P196.CarrySwitchLiteralCutoff

/-! Literal bounded collars for one maximal infinite mask of actual rows.
The eventual actual low-switch bound remains an explicit hypothesis. -/
namespace N152CarrySeparation.CarrySwitchOriginalLiteralCutoff
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchLiteralCutoff
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A cofinally realized maximal mask has a common literal cutoff:
every actual row with the same control and all mask lengths at least H
has every other run length below H, once its actual time is at least H.
Arbitrarily late witnesses with arbitrary common reserves are retained. -/
theorem eventual_original_literal_collar_bound
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B) :
    ∃ pattern center : List Nat,
      pattern.length≤78*(6*B+5)+1 ∧ center.length≤1 ∧
      ∃ profile : Fin pattern.length → Option Nat,
        (∃ i, profile i=none) ∧
        MaximalProfile (ActualControl q L threshold pattern center)
          (actualLengths q L pattern.length) profile ∧
        ∃ H,
          (∀ n (rs : List Run), H≤n → threshold+12≤n →
            Reduced rs →
            expand rs=halfWord (rows q L n) (fullWidth q L n) →
            rs.map Prod.fst=pattern →
            centerWord (rows q L n) (fullWidth q L n)=center →
            (∀ j, profile j=none → H≤((rs.getD j.val (0,0)).2)) →
            ∀ i, profile i≠none → ((rs.getD i.val (0,0)).2)<H) ∧
          ∀ T K, ∃ n, ∃ rs : List Run,
            T≤n ∧ threshold+12≤n ∧ Reduced rs ∧
            expand rs=halfWord (rows q L n) (fullWidth q L n) ∧
            rs.map Prod.fst=pattern ∧
            centerWord (rows q L n) (fullWidth q L n)=center ∧
            rs.length=pattern.length ∧
            ∀ i, coordinateMatch (profile i) K ((rs.getD i.val (0,0)).2) := by
  obtain ⟨pattern,center,hPattern,hCenter,profile,hInfinite,hMaximal,
      hBounds,hProfiles,hActual⟩ :=
    eventual_original_maximal_run_profile q L B threshold ha hLow
  have hDown : Downward (ActualControl q L threshold pattern center) := by
    intro A B n hAB h
    exact h
  obtain ⟨H,hH⟩ := maximal_literal_cutoff
    (ActualControl q L threshold pattern center)
    (actualLengths q L pattern.length) profile hDown hMaximal
  refine ⟨pattern,center,hPattern,hCenter,profile,hInfinite,hMaximal,H,?_,hActual⟩
  intro n rs hn hLate hReduced hExpand hLabels hCenters hMask i hi
  have hCanonical : actualRuns q L n=rs :=
    reducedRuns_eq (halfWord (rows q L n) (fullWidth q L n)) rs hReduced hExpand
  have hControl : ActualControl q L threshold pattern center H n := by
    refine ⟨hLate,?_,hCenters⟩
    rw [hCanonical]
    exact hLabels
  have hActualMask : ∀ j, profile j=none →
      H≤actualLengths q L pattern.length n j := by
    intro j hj
    change H≤(((actualRuns q L n).getD j.val (0,0)).2)
    rw [hCanonical]
    exact hMask j hj
  have hBound := hH n hn hControl hActualMask i hi
  change (((actualRuns q L n).getD i.val (0,0)).2)<H at hBound
  rw [hCanonical] at hBound
  exact hBound

#print axioms eventual_original_literal_collar_bound
end N152CarrySeparation.CarrySwitchOriginalLiteralCutoff
