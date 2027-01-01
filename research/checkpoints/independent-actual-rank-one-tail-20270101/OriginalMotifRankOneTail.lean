import P196.OriginalMotifTwoStockObstruction
import P196.CarrySwitchOriginalLeastRankTail

/-! Conditional integration: a supplied finite nonempty motif attachment
forces every actual cofinal run profile to have exactly one infinite
coordinate. In the bounded-low-switch branch it removes the strict
extension alternative of the already-qualified least-rank tail theorem.
The two-stock and spatial-period parents remain source-only.
No existence of attachment, bounded switches, or original196 safety
is asserted. -/
namespace P196.OriginalMotifRankOneTail
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifTwoStockObstruction
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile rank)
open N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank
  (actual_profile_rank_pos)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open N152CarrySeparation.CarrySwitchStockCycleReturns (cycleStockShift actualStock)
open N152CarrySeparation.CarrySwitchOriginalLeastRankTail
  (least_actual_rank_tail_or_strict_extension)
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem unique_none_rank_le_one (d : Nat) :
    ∀ p : Fin d → Option Nat,
      (∀ i j : Fin d, p i = none → p j = none → i = j) →
      infiniteRank d p ≤ 1 := by
  induction d with
  | zero =>
    intro p _
    change 0 ≤ 1
    omega
  | succ d ih =>
    intro p hu
    change (if p 0 = none then 1 else 0) +
      infiniteRank d (fun i => p i.succ) ≤ 1
    by_cases h0 : p 0 = none
    · have hz : infiniteRank d (fun i => p i.succ) = 0 := by
        apply Classical.byContradiction
        intro hn
        have hpos : 0 < infiniteRank d (fun i => p i.succ) := by omega
        obtain ⟨i,hi⟩ := (infiniteRank_positive_iff d _).mp hpos
        have he := hu 0 i.succ h0 hi
        have hv := congrArg (fun j : Fin (d+1) => j.val) he
        change 0 = i.val+1 at hv
        omega
      rw [if_pos h0,hz] <;> omega
    · have ht : infiniteRank d (fun i => p i.succ) ≤ 1 := by
        apply ih
        intro i j hi hj
        have he := hu i.succ j.succ hi hj
        have hv := congrArg (fun k : Fin (d+1) => k.val) he
        change i.val+1 = j.val+1 at hv
        exact Fin.ext (by omega)
      rw [if_neg h0] <;> omega

/-- If even one literal original motif attachment exists, any actual
cofinal profile on its whole original trajectory has exactly one
infinite coordinate. No low-switch bound is used by this result. -/
theorem late_attachment_actual_rank_one
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat)
    (hnonempty : (C.frame v).motif ≠ [])
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    rank c = 1 := by
  have hu : ∀ i j : Fin c.1.1.length,
      c.2 i = none → c.2 j = none → i = j := by
    intro i j hi hj
    by_cases hlt : i.val < j.val
    · exact False.elim ((no_late_motif_of_two_actual_stocks
        q L threshold ha c hc i j hlt hi hj u C v k hnonempty) he)
    · by_cases hgt : j.val < i.val
      · exact False.elim ((no_late_motif_of_two_actual_stocks
          q L threshold ha c hc j i hgt hj hi u C v k hnonempty) he)
      · exact Fin.ext (by omega)
  have hle : rank c ≤ 1 := unique_none_rank_le_one _ c.2 hu
  have hpos := actual_profile_rank_pos q L threshold ha c hc
  omega

/-- The complete existing least-rank alternative, with its strict
extension branch eliminated by the new attachment obstruction.
All physical tail clauses, common start, affine stock law, exact
centers and original update are retained. -/
theorem late_attachment_actual_single_stock_tail
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : Admissible L q)
    (hLow : ∀ t, threshold ≤ t →
      (transitionSupport (halfWidth q L t) (low q L t)).length ≤ B)
    (u : Nat) {r : Nat} (C : MotifDynamics r) (v : Fin r) (k : Nat)
    (hnonempty : (C.frame v).motif ≠ [])
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∃ d : Candidate, ActualProfile q L threshold d ∧
      rank d = 1 ∧
      ∃ a p G : Nat,
        0 < p ∧
        (∀ j : Nat, iterate profileSuccessor (a+p+j) d =
          iterate profileSuccessor (a+j) d) ∧
        G = profileGrowthCount (iterate profileSuccessor a d) p ∧
        (0 < G ∧ G % 2 = 0 ∧ 2*G ≤ p ∧ p ≤ 4*G ∧ 4 ≤ p) ∧
        (∀ i : Nat,
          0 ≤ cycleStockShift (iterate profileSuccessor a d) p i) ∧
        ∀ T : Nat, ∃ n : Nat, T ≤ n ∧
          (∀ k : Nat,
            Realizes q L threshold (iterate profileSuccessor a d)
              (2*p+3) (n+p*k)) ∧
          (∀ j : Nat,
            Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
            Reduced (actualRuns q L (n+j)) ∧
            expand (actualRuns q L (n+j)) =
              halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
            Realizes q L threshold
              (iterate profileSuccessor j (iterate profileSuccessor a d)) 3 (n+j)) ∧
          (∀ j : Nat,
            rows q L (n+(j+1)) =
              nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
            fullWidth q L (n+(j+1)) =
              nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
          (∀ s k i : Nat,
            actualStock q L (iterate profileSuccessor a d) n (s+p*k) i =
              actualStock q L (iterate profileSuccessor a d) n s i +
                (k : Int)*cycleStockShift (iterate profileSuccessor a d) p i) := by
  obtain ⟨d,hd,hLeast,hPos,hCases⟩ :=
    least_actual_rank_tail_or_strict_extension q L B threshold ha hLow c hc
  have hr : rank d = 1 :=
    late_attachment_actual_rank_one q L threshold ha u C v k hnonempty he d hd
  refine ⟨d,hd,hr,?_⟩
  rcases hCases with hTail | hExtend
  · exact hTail
  · obtain ⟨j,w,hw,hExt,hNo,hStrict⟩ := hExtend
    let e : Candidate := ⟨(iterate profileSuccessor j d).1,w⟩
    have heA : ActualProfile q L threshold e := hw.1
    have heR : rank e = 1 :=
      late_attachment_actual_rank_one q L threshold ha u C v k hnonempty he e heA
    change rank d < rank e at hStrict
    omega

#print axioms unique_none_rank_le_one
#print axioms late_attachment_actual_rank_one
#print axioms late_attachment_actual_single_stock_tail
end P196.OriginalMotifRankOneTail
