import P196.CarrySwitchPhysicalProfileSuccessor
import P196.CarrySwitchOriginalPredecessor

/-! Deterministic actual one-step successor of a realized original profile.
The source and target controls, finite values, infinite reserves, true centers
and actual times n/n+1 are retained together. No rank-retention or cycle
premise is introduced. -/
namespace N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def markedPattern (pattern : List Nat)
    (p : Fin pattern.length → Option Nat) : List MarkedRun :=
  List.ofFn (fun i => (pattern[i],p i))

def targetMarked (pattern center : List Nat)
    (p : Fin pattern.length → Option Nat) : List MarkedRun :=
  successor (markedPattern pattern p) center.head?

def targetPattern (pattern center : List Nat)
    (p : Fin pattern.length → Option Nat) : List Nat :=
  (targetMarked pattern center p).map Prod.fst

def targetCenter (pattern center : List Nat)
    (p : Fin pattern.length → Option Nat) : List Nat :=
  (successorCenter (markedPattern pattern p) center.head?).toList

def targetProfile (pattern center : List Nat)
    (p : Fin pattern.length → Option Nat) :
    Fin (targetPattern pattern center p).length → Option Nat :=
  fun i => ((targetMarked pattern center p).getD i.val (0,none)).2

private theorem marked_get (pattern : List Nat)
    (p : Fin pattern.length → Option Nat) (i : Nat) (hi : i<pattern.length) :
    (markedPattern pattern p).getD i (0,none)=(pattern[i],p ⟨i,hi⟩) := by
  rw [getD_at _ i (0,none) (by
    simpa only [markedPattern,List.length_ofFn] using hi)]
  simp only [markedPattern,List.getElem_ofFn]

private theorem marked_fits (pattern : List Nat)
    (p : Fin pattern.length → Option Nat) (rs : List Run) (K : Nat)
    (hLabels : rs.map Prod.fst=pattern)
    (hFit : ∀ i, coordinateMatch (p i) K ((rs.getD i.val (0,0)).2)) :
    Fits K (markedPattern pattern p) rs := by
  have hLength : rs.length=pattern.length := by
    have h := congrArg List.length hLabels
    simpa only [List.length_map] using h
  apply fits_of_getD
  · simpa only [markedPattern,List.length_ofFn] using hLength.symm
  · intro i hi
    have hiP : i<pattern.length := by
      simpa only [markedPattern,List.length_ofFn] using hi
    have hiR : i<rs.length := by omega
    have hiMap : i<(rs.map Prod.fst).length := by
      simpa only [List.length_map] using hiR
    rw [marked_get pattern p i hiP]
    refine ⟨?_,hFit ⟨i,hiP⟩⟩
    have h := congrArg (fun xs : List Nat => xs.getD i 0) hLabels
    rw [getD_at (rs.map Prod.fst) i 0 hiMap,getD_at pattern i 0 hiP,
      List.getElem_map] at h
    rw [getD_at rs i (0,0) hiR]
    exact h.symm

private theorem original_center_option (q : Nat → Nat) (L : Nat)
    (center : List Nat) (h : centerWord q L=center) :
    inputCenter L q=center.head? := by
  have ht : (inputCenter L q).toList=center := by
    unfold inputCenter
    change (if L%2=0 then none else some (q (L/2))).toList=center
    have hc := h
    unfold centerWord at hc
    by_cases he : L%2=0
    · simpa only [if_pos he,Option.toList] using hc
    · simpa only [if_neg he,Option.toList] using hc
  have hh := congrArg List.head? ht
  cases hc : inputCenter L q with
  | none => simpa only [hc,Option.toList,List.head?_nil] using hh
  | some a => simpa only [hc,Option.toList,List.head?_cons] using hh

/-- The displayed target vector uses exactly the existing infiniteRank. -/
theorem original_successor_rank
    (pattern center : List Nat) (p : Fin pattern.length → Option Nat) :
    infiniteRank (targetPattern pattern center p).length
        (targetProfile pattern center p) ≤ infiniteRank pattern.length p := by
  have h := successor_rank_le (markedPattern pattern p) center.head?
  rw [← rank_eq_infiniteRank,← rank_eq_infiniteRank] at h
  have hSource : rank (markedPattern pattern p)=infiniteRank pattern.length p :=
    rank_ofFn pattern.length (fun i => (pattern[i],p i))
  have hTarget : rank (targetMarked pattern center p)=
      infiniteRank (targetPattern pattern center p).length
        (targetProfile pattern center p) := by
    simpa only [targetPattern,targetProfile,List.length_map] using
      rank_eq_getD (targetMarked pattern center p)
  change rank (targetMarked pattern center p)≤rank (markedPattern pattern p) at h
  rw [hTarget,hSource] at h
  exact h

/-- A realized original profile has a deterministic realized successor on
the SAME actual n/n+1 rows. Source and target reserves hold simultaneously.
The target rank cannot exceed the source rank. -/
theorem original_realized_profile_successor
    (q : Nat → Nat) (L threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (pattern center : List Nat) (p : Fin pattern.length → Option Nat)
    (hProfile : Profile (ActualControl q L threshold pattern center)
      (actualLengths q L pattern.length) p) :
    JointActualProfiles q L threshold pattern center
      (targetPattern pattern center p) (targetCenter pattern center p)
      p (targetProfile pattern center p) ∧
    Profile (ActualControl q L threshold (targetPattern pattern center p)
      (targetCenter pattern center p))
      (actualLengths q L (targetPattern pattern center p).length)
      (targetProfile pattern center p) ∧
    infiniteRank (targetPattern pattern center p).length
      (targetProfile pattern center p)≤infiniteRank pattern.length p := by
  let ms := markedPattern pattern p
  have hJoint : JointActualProfiles q L threshold pattern center
      (targetPattern pattern center p) (targetCenter pattern center p)
      p (targetProfile pattern center p) := by
    intro K
    let H := max K 1
    have hH : 0<H := by
      have hh := Nat.le_max_right K 1
      dsimp only [H]
      omega
    have hKH : K≤H := Nat.le_max_left K 1
    have hKSource : K≤H+2 := by omega
    obtain ⟨n,hn,hControl,hFits⟩ := hProfile (H+2)
    change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=pattern ∧
      centerWord (rows q L n) (fullWidth q L n)=center at hControl
    have hSourceRuns := reducedRuns_spec
      (halfWord (rows q L n) (fullWidth q L n))
    have hMarked : Fits (H+2) ms (actualRuns q L n) :=
      marked_fits pattern p (actualRuns q L n) (H+2) hControl.2.1 hFits
    obtain ⟨ss,hReduced,hExpand,hOut,hCenter,hRank,hUnique⟩ :=
      original_profile_successor (rows q L n) (fullWidth q L n)
        (original_row_bounds q L ha n).1 ms (actualRuns q L n) H hH
        hSourceRuns.1 hSourceRuns.2 hMarked
    have hc := original_center_option (rows q L n) (fullWidth q L n)
      center hControl.2.2
    rw [hc] at hOut hCenter
    have hCanonical : actualRuns q L (n+1)=ss :=
      reducedRuns_eq (halfWord (rows q L (n+1)) (fullWidth q L (n+1)))
        ss hReduced hExpand
    have hTarget : ActualControl q L threshold (targetPattern pattern center p)
        (targetCenter pattern center p) K (n+1) := by
      change threshold+12≤n+1 ∧
        (actualRuns q L (n+1)).map Prod.fst=targetPattern pattern center p ∧
        centerWord (rows q L (n+1)) (fullWidth q L (n+1))=
          targetCenter pattern center p
      refine ⟨by omega,?_,hCenter⟩
      rw [hCanonical]
      exact (fits_labels H (targetMarked pattern center p) ss hOut).symm
    refine ⟨n,by omega,hControl,hTarget,?_,?_⟩
    · intro i
      exact coordinateMatch_downward (p i) K (H+2)
        (actualLengths q L pattern.length n i) hKSource (hFits i)
    · intro i
      have hi : i.val<(targetMarked pattern center p).length := by
        simpa only [targetPattern,List.length_map] using i.isLt
      have ht := (fits_getD H (targetMarked pattern center p) ss
        hOut i.val hi).2
      have htK := coordinateMatch_downward
        ((targetMarked pattern center p).getD i.val (0,none)).2 K H
        (ss.getD i.val (0,0)).2 hKH ht
      change coordinateMatch ((targetMarked pattern center p).getD i.val (0,none)).2
        K ((actualRuns q L (n+1)).getD i.val (0,0)).2
      rw [hCanonical]
      exact htK
  refine ⟨hJoint,?_,original_successor_rank pattern center p⟩
  intro K
  obtain ⟨n,hn,hSource,hTarget,hSourceFits,hTargetFits⟩ := hJoint K
  exact ⟨n+1,by omega,hTarget,hTargetFits⟩


private theorem coordinate_cofinal_unique (o u : Option Nat)
    (h : ∀ K, ∃ n, coordinateMatch o K n ∧ coordinateMatch u K n) :
    o=u := by
  cases o with
  | none =>
      cases u with
      | none => rfl
      | some b =>
          obtain ⟨n,hn,hb⟩ := h (b+1)
          change b+1≤n at hn
          change n=b at hb
          omega
  | some a =>
      cases u with
      | none =>
          obtain ⟨n,ha,hn⟩ := h (a+1)
          change n=a at ha
          change a+1≤n at hn
          omega
      | some b =>
          obtain ⟨n,ha,hb⟩ := h 0
          change n=a at ha
          change n=b at hb
          exact congrArg some (ha.symm.trans hb)

private theorem fits_cofinal_unique (ps qs : List MarkedRun)
    (h : ∀ K, ∃ rs : List Run, Fits K ps rs ∧ Fits K qs rs) :
    ps=qs := by
  induction ps generalizing qs with
  | nil =>
      cases qs with
      | nil => rfl
      | cons q qs =>
          rcases q with ⟨b,u⟩
          obtain ⟨rs,hp,hq⟩ := h 0
          cases rs with
          | nil => exact False.elim hq
          | cons r rs => exact False.elim hp
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases qs with
      | nil =>
          obtain ⟨rs,hp,hq⟩ := h 0
          cases rs with
          | nil => exact False.elim hp
          | cons r rs => exact False.elim hq
      | cons q qs =>
          rcases q with ⟨b,u⟩
          have hab : a=b := by
            obtain ⟨rs,hp,hq⟩ := h 0
            cases rs with
            | nil => exact False.elim hp
            | cons r rs =>
                rcases r with ⟨c,n⟩
                exact hp.1.trans hq.1.symm
          have hou : o=u := by
            apply coordinate_cofinal_unique o u
            intro K
            obtain ⟨rs,hp,hq⟩ := h K
            cases rs with
            | nil => exact False.elim hp
            | cons r rs =>
                rcases r with ⟨c,n⟩
                exact ⟨n,hp.2.1,hq.2.1⟩
          have hTail : ∀ K, ∃ rs : List Run, Fits K ps rs ∧ Fits K qs rs := by
            intro K
            obtain ⟨rs,hp,hq⟩ := h K
            cases rs with
            | nil => exact False.elim hp
            | cons r rs =>
                rcases r with ⟨c,n⟩
                exact ⟨rs,hp.2.2,hq.2.2⟩
          have ht := ih qs hTail
          subst b
          subst u
          exact congrArg (List.cons (a,o)) ht

private theorem joint_target_same_word
    (q : Nat → Nat) (L threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (sp sc tp tc : List Nat)
    (p : Fin sp.length → Option Nat) (r : Fin tp.length → Option Nat)
    (hJoint : JointActualProfiles q L threshold sp sc tp tc p r) (K : Nat) :
    ∃ ss : List Run,
      Fits K (targetMarked sp sc p) ss ∧ Fits K (markedPattern tp r) ss ∧
      tp=targetPattern sp sc p ∧ tc=targetCenter sp sc p := by
  let H := max K 1
  have hH : 0<H := by
    have hh := Nat.le_max_right K 1
    dsimp only [H]
    omega
  have hKH : K≤H := Nat.le_max_left K 1
  have hKSource : K≤H+2 := by omega
  obtain ⟨n,hn,hSC,hTC,hS,hT⟩ := hJoint (H+2)
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=sp ∧
    centerWord (rows q L n) (fullWidth q L n)=sc at hSC
  change threshold+12≤n+1 ∧ (actualRuns q L (n+1)).map Prod.fst=tp ∧
    centerWord (rows q L (n+1)) (fullWidth q L (n+1))=tc at hTC
  have hSourceRuns := reducedRuns_spec
    (halfWord (rows q L n) (fullWidth q L n))
  have hMarked := marked_fits sp p (actualRuns q L n) (H+2) hSC.2.1 hS
  obtain ⟨ss,hReduced,hExpand,hOut,hCenter,hRank,hUnique⟩ :=
    original_profile_successor (rows q L n) (fullWidth q L n)
      (original_row_bounds q L ha n).1 (markedPattern sp p)
      (actualRuns q L n) H hH hSourceRuns.1 hSourceRuns.2 hMarked
  have hc := original_center_option (rows q L n) (fullWidth q L n)
    sc hSC.2.2
  rw [hc] at hOut hCenter
  have hCanonical : actualRuns q L (n+1)=ss :=
    reducedRuns_eq (halfWord (rows q L (n+1)) (fullWidth q L (n+1)))
      ss hReduced hExpand
  have hTargetMarked : Fits (H+2) (markedPattern tp r) ss := by
    have ht := marked_fits tp r (actualRuns q L (n+1)) (H+2) hTC.2.1 hT
    rw [hCanonical] at ht
    exact ht
  have hTargetLabels : ss.map Prod.fst=tp := by
    simpa only [hCanonical] using hTC.2.1
  have hComputedLabels : (targetMarked sp sc p).map Prod.fst=ss.map Prod.fst :=
    fits_labels H (targetMarked sp sc p) ss hOut
  have hLabels : tp=targetPattern sp sc p :=
    hTargetLabels.symm.trans hComputedLabels.symm
  have hTrueCenter : tc=targetCenter sp sc p := hTC.2.2.symm.trans hCenter
  exact ⟨ss,
    fits_downward K H hKH (targetMarked sp sc p) ss hOut,
    fits_downward K (H+2) hKSource (markedPattern tp r) ss hTargetMarked,
    hLabels,hTrueCenter⟩

/-- Every jointly realized original target is the computed successor, with
its exact labels, true center and finite/infinite coordinates. The comparison
uses the SAME target word for each simultaneous reserve. -/
theorem joint_actual_target_is_successor
    (q : Nat → Nat) (L threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (sp sc tp tc : List Nat)
    (p : Fin sp.length → Option Nat) (r : Fin tp.length → Option Nat)
    (hJoint : JointActualProfiles q L threshold sp sc tp tc p r) :
    markedPattern tp r=targetMarked sp sc p ∧
    tp=targetPattern sp sc p ∧ tc=targetCenter sp sc p := by
  have hAll := joint_target_same_word q L threshold ha sp sc tp tc p r hJoint
  have hMarks : markedPattern tp r=targetMarked sp sc p := by
    apply fits_cofinal_unique
    intro K
    obtain ⟨ss,hComputed,hGiven,hLabels,hCenter⟩ := hAll K
    exact ⟨ss,hGiven,hComputed⟩
  obtain ⟨ss,hComputed,hGiven,hLabels,hCenter⟩ := hAll 0
  exact ⟨hMarks,hLabels,hCenter⟩

/-- Rank nonincrease for any existing SAME-n/n+1 original joint profiles.
No independently chosen target or rank-retention premise is required. -/
theorem joint_actual_profiles_rank_nonincrease
    (q : Nat → Nat) (L threshold : Nat) (ha : FoldedDecimal.Admissible L q)
    (sp sc tp tc : List Nat)
    (p : Fin sp.length → Option Nat) (r : Fin tp.length → Option Nat)
    (hJoint : JointActualProfiles q L threshold sp sc tp tc p r) :
    infiniteRank tp.length r≤infiniteRank sp.length p := by
  have hTarget := joint_actual_target_is_successor q L threshold ha
    sp sc tp tc p r hJoint
  have h := successor_rank_le (markedPattern sp p) sc.head?
  rw [← rank_eq_infiniteRank,← rank_eq_infiniteRank] at h
  change rank (targetMarked sp sc p)≤rank (markedPattern sp p) at h
  have hs : rank (markedPattern sp p)=infiniteRank sp.length p :=
    rank_ofFn sp.length (fun i => (sp[i],p i))
  have ht : rank (markedPattern tp r)=infiniteRank tp.length r :=
    rank_ofFn tp.length (fun i => (tp[i],r i))
  rw [← hTarget.1,ht,hs] at h
  exact h

#print axioms original_successor_rank
#print axioms original_realized_profile_successor
#print axioms joint_actual_target_is_successor
#print axioms joint_actual_profiles_rank_nonincrease
end N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
