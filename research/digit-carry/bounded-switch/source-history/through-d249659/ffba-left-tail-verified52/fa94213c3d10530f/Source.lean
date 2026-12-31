import P196.CarrySwitchMaximalRuns
import P196.CarrySwitchRecurrentCollars

/-! A finite recurrent collar cover for the SAME original actual row family.
Every retained profile has arbitrarily late actual reduced witnesses with
arbitrary common reserves. The actual eventual low-switch bound remains
explicit; no transition edge, periodic control cycle or P196 claim is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalRecurrentCollars
open PaperThreeRun
open N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchRecurrentCollars
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def OriginalProfileWitnesses (q : Nat → Nat) (L threshold : Nat)
    (pattern center : List Nat) (p : Fin pattern.length → Option Nat) : Prop :=
  ∀ T K, ∃ n, ∃ rs : List Run,
    T≤n ∧ threshold+12≤n ∧ Reduced rs ∧
    expand rs=halfWord (rows q L n) (fullWidth q L n) ∧
    rs.map Prod.fst=pattern ∧
    centerWord (rows q L n) (fullWidth q L n)=center ∧
    rs.length=pattern.length ∧
    ∀ i, coordinateMatch (p i) K ((rs.getD i.val (0,0)).2)

/-- Any realized profile of the canonical actual control has full original
reduced-row witnesses, not merely a tuple in an abstract numerical box. -/
theorem actual_profile_witnesses
    (q : Nat → Nat) (L threshold : Nat) (pattern center : List Nat)
    (p : Fin pattern.length → Option Nat)
    (hp : Profile (ActualControl q L threshold pattern center)
      (actualLengths q L pattern.length) p) :
    OriginalProfileWitnesses q L threshold pattern center p := by
  intro T K
  obtain ⟨n,hn,hControl,hFits⟩ := hp (max T K)
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
    centerWord (rows q L n) (fullWidth q L n)=center at hControl
  have hT : T≤max T K := Nat.le_max_left T K
  have hK : K≤max T K := Nat.le_max_right T K
  have hEncoding := reducedRuns_spec
    (halfWord (rows q L n) (fullWidth q L n))
  have hLength : (actualRuns q L n).length=pattern.length := by
    have hh := congrArg List.length hControl.2.1
    simpa only [List.length_map] using hh
  refine ⟨n,actualRuns q L n,Nat.le_trans hT hn,hControl.1,
    hEncoding.1,hEncoding.2,hControl.2.1,hControl.2.2,hLength,?_⟩
  intro i
  exact coordinateMatch_downward (p i) K (max T K)
    (actualLengths q L pattern.length n i) hK (hFits i)

/-- One finite family of realized maximal profiles covers every sufficiently
late/deep literal original collar with the selected labels and true center. -/
theorem eventual_original_recurrent_collar_cover
    (q : Nat → Nat) (L B threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B) :
    ∃ pattern center : List Nat,
      pattern.length≤78*(6*B+5)+1 ∧ center.length≤1 ∧
      ∃ profile : Fin pattern.length → Option Nat,
        (∃ i, profile i=none) ∧
        MaximalProfile (ActualControl q L threshold pattern center)
          (actualLengths q L pattern.length) profile ∧
        ∃ (profiles : List (Fin pattern.length → Option Nat)) (H : Nat),
          (∀ p, p∈profiles →
            MaximalProfile (ActualControl q L threshold pattern center)
              (actualLengths q L pattern.length) p ∧
            Extends profile p ∧ Extends p profile ∧
            OriginalProfileWitnesses q L threshold pattern center p) ∧
          (∀ n (rs : List Run), H≤n → threshold+12≤n →
            Reduced rs →
            expand rs=halfWord (rows q L n) (fullWidth q L n) →
            rs.map Prod.fst=pattern →
            centerWord (rows q L n) (fullWidth q L n)=center →
            (∀ j, profile j=none → H≤((rs.getD j.val (0,0)).2)) →
            ∃ p∈profiles, ∀ i, profile i≠none →
              p i=some ((rs.getD i.val (0,0)).2)) ∧
          OriginalProfileWitnesses q L threshold pattern center profile := by
  obtain ⟨pattern,center,hPattern,hCenter,profile,hInfinite,hMaximal,
      hBounds,hProfiles,hActual⟩ :=
    eventual_original_maximal_run_profile q L B threshold ha hLow
  have hDown : Downward (ActualControl q L threshold pattern center) := by
    intro A B n hAB h
    exact h
  obtain ⟨profiles,H,hNodes,hCover⟩ := finite_eventual_recurrent_collar_cover
    (ActualControl q L threshold pattern center)
    (actualLengths q L pattern.length) profile hDown hMaximal
  refine ⟨pattern,center,hPattern,hCenter,profile,hInfinite,hMaximal,
    profiles,H,?_,?_,hActual⟩
  · intro p hp
    have hNode := hNodes p hp
    exact ⟨hNode.1,hNode.2.1,hNode.2.2,
      actual_profile_witnesses q L threshold pattern center p hNode.1.1⟩
  · intro n rs hn hLate hReduced hExpand hLabels hCenters hMask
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
    obtain ⟨p,hp,hFinite⟩ := hCover n hn hControl hActualMask
    refine ⟨p,hp,?_⟩
    intro i hi
    have hValue := hFinite i hi
    change p i=some (((actualRuns q L n).getD i.val (0,0)).2) at hValue
    rw [hCanonical] at hValue
    exact hValue

#print axioms actual_profile_witnesses
#print axioms eventual_original_recurrent_collar_cover
end N152CarrySeparation.CarrySwitchOriginalRecurrentCollars
