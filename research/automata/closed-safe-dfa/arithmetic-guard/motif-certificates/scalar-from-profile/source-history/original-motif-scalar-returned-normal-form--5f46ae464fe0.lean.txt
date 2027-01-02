import P196.OriginalMotifScalarFromProfile
import P196.OriginalMotifAllPhaseNormalForm

/-! Exact returned-path scalar normal form when the attached original
trajectory has one cofinal ActualProfile. The finite path is closed
using its literal full Frame return. The already-qualified all-phase
power normal form is reused once; no new carry law or scalar-cycle
exclusion is assumed. The source-only scalar-from-profile parent must
qualify first. -/
namespace P196.OriginalMotifScalarReturnedNormalForm
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget P196.OriginalMotifAllPhaseNormalForm
open P196.OriginalMotifScalarFromProfile
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private def closedDynamics (p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0) : MotifDynamics p := by
  refine ⟨fun i => f i.val,
    fun i => if h : i.val+1 < p then ⟨i.val+1,h⟩ else ⟨0,hp⟩,?_⟩
  intro i
  dsimp only
  split
  · exact e i.val i.isLt
  · rename_i h
    have he : i.val+1 = p := by have hi := i.isLt; omega
    simpa only [he,hr] using e i.val i.isLt

private theorem lengthOneSingleton (xs : List Nat) (h : xs.length = 1) :
    ∃ a : Nat, xs = [a] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => exact ⟨a,rfl⟩
    | cons b xs => simp only [List.length_cons] at h; omega

/-- Exact same-period, same-entry scalar normal form for any supplied
base-safe returned original path that actually attaches to a trajectory
with a cofinal full profile. Every phase, including the returned endpoint,
has a one-letter motif. Left/right caps, true centers, original ports and
finish states remain literal. No proof of a scalar return, profile, or
attachment for literal196 is supplied. -/
theorem actual_profile_returned_scalar_normal_form
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (u p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j < p → noBadDFA.accepts ((f j).word 0))
    (hne : (f 0).motif ≠ []) (k : Nat)
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (f 0).word k) :
    ∃ (g : Nat → Frame) (k' : Nat)
      (d : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧
      (∀ j, j < p → noBadDFA.accepts ((g j).word 0)) ∧
      foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
        (g 0).word k' ∧
      (∀ j, (g j).left = (f j).left ∧
        (g j).right = (f j).right ∧ (g j).center = (f j).center) ∧
      (∀ j (hj : j < p),
        (d j hj).port = (e j hj).port ∧
        (d j hj).finish = (e j hj).finish) ∧
      (∀ j, j ≤ p → ∃ a : Nat, (g j).motif = [a]) := by
  obtain ⟨g,k',d,hgr,hgs,hge,hcaps,hports,hlen,hprim⟩ :=
    returning_cycle_all_phase_power_normal_form
      p hp f e hr hs hne
      (foldPrefix (iterPairs q L u).1 (iterPairs q L u).2) k he
  let C := closedDynamics p hp g d hgr
  let v : Fin p := ⟨0,hp⟩
  have hv : C.frame v = g 0 := rfl
  have hne' : (C.frame v).motif ≠ [] := by
    rw [hv]
    exact (hprim 0 (Nat.zero_le p)).1
  have hentry : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k' := by rw [hv]; exact hge
  have hpr : ∀ i : Fin p, ∀ (B : List Nat) (r : Nat),
      B ≠ [] → 1 < r → (C.frame i).motif ≠ motifPower B r := by
    intro i
    change ∀ (B : List Nat) (r : Nat),
      B ≠ [] → 1 < r → (g i.val).motif ≠ motifPower B r
    exact (hprim i.val (Nat.le_of_lt i.isLt)).2
  have hm := primitive_attachment_of_actual_profile_is_scalar
    q L threshold ha c hc u C v k' hne' hentry hpr
  rw [hv] at hm
  have hall : ∀ j, j ≤ p → (g j).motif.length = 1 := by
    intro j
    induction j with
    | zero => intro _; exact hm
    | succ j ih =>
      intro hj
      exact (edge_motif_length (d j (by omega))).trans (ih (by omega))
  exact ⟨g,k',d,hgr,hgs,hge,hcaps,hports,
    fun j hj => lengthOneSingleton (g j).motif (hall j hj)⟩

#print axioms actual_profile_returned_scalar_normal_form
end P196.OriginalMotifScalarReturnedNormalForm
