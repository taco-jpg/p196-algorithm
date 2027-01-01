import P196.CarrySwitchOriginalActualCycleGrowth
import P196.CarrySwitchOriginalContactStableRank
import P196.CarrySwitchStockCycleReturns

/-! Positive signed stock translation for any actual full-profile cycle.
Original admissibility and ActualProfile suffice; a positive period and exact
full Candidate return remain explicit. Every formula belongs to one supplied
finite actual window. SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualStockCycle

open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
open MovingCorridorFlux (prefixSum)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchRunControl
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchOriginalBoundary
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth (profileGrowthCount)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchOriginalStockMass
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalContactRank
open N152CarrySeparation.CarrySwitchOriginalContactStableRank (actual_profile_forward_rank)
open N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- Access adapters copied literally from accepted StockLineage b354,
OriginalStockMass 1a929 and StockCycleReturns 396b. Private names cannot be
imported; these adapters claim no additional mathematics credit. -/
private theorem realizes_fits (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) (h : Realizes q L threshold c K n) :
    Fits K (markedPattern c.1.1 c.2) (actualRuns q L n) := by
  rcases h with ⟨hControl,hFit⟩
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=c.1.1 ∧
    centerWord (rows q L n) (fullWidth q L n)=c.1.2 at hControl
  have hLength : (actualRuns q L n).length=c.1.1.length := by
    have hl := congrArg List.length hControl.2.1
    simpa only [List.length_map] using hl
  apply fits_of_getD
  · simpa only [markedPattern,List.length_ofFn] using hLength.symm
  · intro i hi
    have hiP : i<c.1.1.length := by
      simpa only [markedPattern,List.length_ofFn] using hi
    have hiR : i<(actualRuns q L n).length := by omega
    have hiMap : i<((actualRuns q L n).map Prod.fst).length := by
      simpa only [List.length_map] using hiR
    have hGet : (markedPattern c.1.1 c.2).getD i (0,none) =
        (c.1.1[i],c.2 ⟨i,hiP⟩) := by
      rw [getD_at _ i _ hi]
      simp only [markedPattern,List.getElem_ofFn]
      change (c.1.1[i],c.2 ⟨i,hiP⟩)=(c.1.1[i],c.2 ⟨i,hiP⟩)
      rfl
    rw [hGet]
    refine ⟨?_,hFit ⟨i,hiP⟩⟩
    have hh := congrArg (fun xs : List Nat => xs.getD i 0) hControl.2.1
    change ((actualRuns q L n).map Prod.fst).getD i 0=c.1.1.getD i 0 at hh
    rw [getD_at _ i 0 hiMap,getD_at _ i 0 hiP,List.getElem_map] at hh
    rw [getD_at _ i (0,0) hiR]
    exact hh.symm

private theorem realizes_center (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) (h : Realizes q L threshold c K n) :
    inputCenter (fullWidth q L n) (rows q L n)=c.1.2.head? := by
  have hc := h.1.2.2
  change centerWord (rows q L n) (fullWidth q L n)=c.1.2 at hc
  have ht : (inputCenter (fullWidth q L n) (rows q L n)).toList=c.1.2 := by
    unfold inputCenter
    unfold centerWord at hc
    by_cases he : fullWidth q L n%2=0
    · simpa only [if_pos he,Option.toList] using hc
    · simpa only [if_neg he,Option.toList] using hc
  have hh := congrArg List.head? ht
  cases he : inputCenter (fullWidth q L n) (rows q L n) with
  | none => simpa only [he,Option.toList,List.head?_nil] using hh
  | some a => simpa only [he,Option.toList,List.head?_cons] using hh

private theorem sum_le_of_getD (xs ys : List Nat)
    (hLength : xs.length=ys.length)
    (hGet : ∀ i, i<xs.length → xs.getD i 0≤ys.getD i 0) :
    xs.sum≤ys.sum := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.sum_nil]
      exact Nat.zero_le _
  | cons x xs ih =>
      cases ys with
      | nil =>
          simp only [List.length_cons,List.length_nil] at hLength
          omega
      | cons y ys =>
          have hTailLength : xs.length=ys.length := by
            simp only [List.length_cons] at hLength
            omega
          have hHead := hGet 0 (by simp only [List.length_cons]; omega)
          change x≤y at hHead
          have hTail : ∀ i, i<xs.length → xs.getD i 0≤ys.getD i 0 := by
            intro i hi
            have hh := hGet (i+1) (by simp only [List.length_cons]; omega)
            simpa only [List.getD_cons_succ] using hh
          have hSum := ih ys hTailLength hTail
          simp only [List.sum_cons]
          omega

private theorem actual_stock_prefix
    (q : Nat → Nat) (L : Nat) (c : Candidate) (n t i : Nat)
    (hStep : ∀ j, j<t →
      actualStock q L c n (j+1) i =
        actualStock q L c n j i + profileStockShift c i j) :
    ∀ j, j≤t →
      actualStock q L c n j i =
        actualStock q L c n 0 i + prefixSum (profileStockShift c i) j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp only [prefixSum, Int.add_zero]
  | succ j ih =>
      intro hj
      have hs := hStep j (by omega)
      have hi := ih (by omega)
      rw [hs, hi]
      simp only [prefixSum, Int.add_assoc]

/-- A same-row stock step needs actual occurrence and equal successor rank.
The accepted physical affine theorem supplies the exact integral translation. -/
theorem actual_rank_preserving_stock_step
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (hRanks : candidateRank (profileSuccessor c)=candidateRank c) (n : Nat)
    (hReal : Realizes q L threshold c 3 n) :
    centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
        (profileSuccessor c).1.2 ∧
    Fits 1 (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
      (actualRuns q L (n+1)) ∧
    ∀ i : Nat,
      Int.ofNat ((stockLengths
        (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
        (actualRuns q L (n+1))).getD i 0) =
      Int.ofNat ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0) +
      signedStockShift (markedPattern c.1.1 c.2) c.1.2.head? i := by
  have hs : rank (markedPattern c.1.1 c.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c := by
    simpa only [markedPattern,
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank] using
      rank_ofFn c.1.1.length (fun i => (c.1.1[i],c.2 i))
  have ht : rank (targetMarked c.1.1 c.1.2 c.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank (profileSuccessor c) := by
    change rank (targetMarked c.1.1 c.1.2 c.2)=
      N152CarrySeparation.CarrySwitchGlobalRank.infiniteRank
        ((targetMarked c.1.1 c.1.2 c.2).map Prod.fst).length
        (fun i => ((targetMarked c.1.1 c.1.2 c.2).getD i.val (0,none)).2)
    have hAt (n : Nat) (hn : n=(targetMarked c.1.1 c.1.2 c.2).length) :
        rank (targetMarked c.1.1 c.1.2 c.2)=
          N152CarrySeparation.CarrySwitchGlobalRank.infiniteRank n
            (fun i : Fin n =>
              ((targetMarked c.1.1 c.1.2 c.2).getD i.val (0,none)).2) := by
      subst n
      exact rank_eq_getD (targetMarked c.1.1 c.1.2 c.2)
    exact hAt _ (by simp only [List.length_map])
  have hRank : rank (successor (markedPattern c.1.1 c.2) c.1.2.head?) =
      rank (markedPattern c.1.1 c.2) :=
    ht.trans (hRanks.trans hs.symm)
  have hJoint := (original_realized_profile_successor q L threshold ha
    c.1.1 c.1.2 c.2 hc).1
  have hMarks :
      markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2 =
        successor (markedPattern c.1.1 c.2) c.1.2.head? :=
    (joint_actual_target_is_successor q L threshold ha c.1.1 c.1.2
      (targetPattern c.1.1 c.1.2 c.2) (targetCenter c.1.1 c.1.2 c.2)
      c.2 (targetProfile c.1.1 c.1.2 c.2) hJoint).1
  have hStep := actual_stock_step_affine q L ha n
    (markedPattern c.1.1 c.2) c.1.2.head?
    (realizes_fits q L threshold c 3 n hReal)
    (realizes_center q L threshold c 3 n hReal) hRank
  rw [← hMarks] at hStep
  exact hStep

/-- Exact translations on a chosen finite actual window. -/
theorem actual_cycle_stock_phases
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (t T H : Nat) :
    ∃ n, T≤n ∧
      CommonWindow q L threshold profileSuccessor c t H n ∧
      ∀ s k, s+p*k≤t →
        iterate profileSuccessor (s+p*k) c = iterate profileSuccessor s c ∧
        ∀ i : Nat,
          actualStock q L c n (s+p*k) i =
            actualStock q L c n s i+(k : Int)*cycleStockShift c p i := by
  have hStable (j : Nat) :
      candidateRank (iterate profileSuccessor j c)=candidateRank c := by
    have hReturn' : iterate profileSuccessor (p*(j+1)) c=c := by
      simpa only [Nat.zero_add,iterate] using
        profile_cycle_phase c p hReturn 0 (j+1)
    have hBound : j≤p*(j+1) := by
      have hm := Nat.mul_le_mul_right (j+1) hp
      simp only [Nat.one_mul] at hm
      omega
    exact periodic_phase_rank c (p*(j+1)) j hReturn' hBound
  obtain ⟨n,hn,hWindow⟩ :=
    actual_profile_common_windows q L threshold ha c hc t T (max H 3)
  have hForward := actual_profile_forward_rank q L threshold ha c hc
  have hEdges (j : Nat) (hj : j<t) (i : Nat) :
      actualStock q L c n (j+1) i =
        actualStock q L c n j i+profileStockShift c i j := by
    have hReal : Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j) :=
      realizes_downward q L threshold (iterate profileSuccessor j c)
        3 (max H 3) (n+j) (Nat.le_max_right H 3)
        (hWindow j (by omega))
    have hRanks :
        candidateRank (profileSuccessor (iterate profileSuccessor j c)) =
          candidateRank (iterate profileSuccessor j c) := by
      simpa only [iterate] using (hStable (j+1)).trans (hStable j).symm
    have hStep := actual_rank_preserving_stock_step q L threshold ha
      (iterate profileSuccessor j c) (hForward j).1 hRanks (n+j) hReal
    simpa only [actualStock,profileStockShift,iterate,Nat.add_assoc] using hStep.2.2 i
  have hSum (j : Nat) (hj : j≤t) (i : Nat) :
      actualStock q L c n j i =
        actualStock q L c n 0 i+prefixSum (profileStockShift c i) j :=
    actual_stock_prefix q L c n t i (fun k hk => hEdges k hk i) j hj
  refine ⟨n,hn,?_,?_⟩
  · intro j hj
    exact realizes_downward q L threshold (iterate profileSuccessor j c)
      H (max H 3) (n+j) (Nat.le_max_left H 3) (hWindow j hj)
  · intro s k hsk
    refine ⟨profile_cycle_phase c p hReturn s k,?_⟩
    intro i
    have hEnd := hSum (s+p*k) hsk i
    have hStart := hSum s (by omega) i
    rw [cycle_prefix_formula c p hReturn s k i] at hEnd
    omega

/-- A positive ordered stock shift without greatest-rank or low-support
hypotheses. The coordinate depends only on the fixed profile and period. -/
theorem actual_cycle_has_positive_stock_shift
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c) :
    ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p i := by
  classical
  obtain ⟨n,hn,hWindow,hPhases⟩ :=
    actual_cycle_stock_phases q L threshold ha c hc p hp hReturn p 0 3
  have hStart : Realizes q L threshold c 3 n := by
    simpa only [iterate,Nat.add_zero] using hWindow 0 (Nat.zero_le p)
  have hEnd : Realizes q L threshold c 3 (n+p) := by
    simpa only [hReturn] using hWindow p (Nat.le_refl p)
  have hLengthStart := stock_lengths_length 3 _ _
    (realizes_fits q L threshold c 3 n hStart)
  have hLengthEnd := stock_lengths_length 3 _ _
    (realizes_fits q L threshold c 3 (n+p) hEnd)
  have hGain := common_window_period_stock_gain
    q L threshold ha c p 3 n hWindow hReturn
  have hGrowth := actual_profile_period_growth q L threshold ha c hc p hp hReturn
  have hPositive : 0<profileGrowthCount c p/2 := by omega
  apply Classical.byContradiction
  intro hNone
  have hGet : ∀ i,
      i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L (n+p))).length →
      (stockLengths (markedPattern c.1.1 c.2) (actualRuns q L (n+p))).getD i 0 ≤
      (stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).getD i 0 := by
    intro i hi
    have hNonpositive : cycleStockShift c p i≤0 := by
      by_contra hNot
      exact hNone ⟨i,by omega,by omega⟩
    have hOnce := (hPhases 0 1 (by omega)).2 i
    have hShift :
        (((stockLengths (markedPattern c.1.1 c.2)
          (actualRuns q L (n+p))).getD i 0) : Int) =
        (((stockLengths (markedPattern c.1.1 c.2)
          (actualRuns q L n)).getD i 0) : Int)+cycleStockShift c p i := by
      change actualStock q L c n (0+p*1) i =
        actualStock q L c n 0 i+(1 : Int)*cycleStockShift c p i at hOnce
      rw [Nat.mul_one,Nat.zero_add,Int.one_mul] at hOnce
      unfold actualStock at hOnce
      rw [hReturn] at hOnce
      simpa only [iterate,Nat.add_zero] using hOnce
    omega
  have hSum := sum_le_of_getD
    (stockLengths (markedPattern c.1.1 c.2) (actualRuns q L (n+p)))
    (stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n))
    (hLengthEnd.trans hLengthStart.symm) hGet
  omega

/-- One positive coordinate is fixed before all duration and reserve
requests. Every phase equality uses the same returned actual starting row. -/
theorem actual_fixed_growing_stock_windows
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c) :
    ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p i ∧
      ∀ t T H, ∃ n, T≤n ∧
        CommonWindow q L threshold profileSuccessor c t H n ∧
        ∀ s k, s+p*k≤t →
          iterate profileSuccessor (s+p*k) c = iterate profileSuccessor s c ∧
          actualStock q L c n (s+p*k) i =
            actualStock q L c n s i+(k : Int)*cycleStockShift c p i ∧
          (0<k → actualStock q L c n s i <
            actualStock q L c n (s+p*k) i) := by
  obtain ⟨i,hi,hPositive⟩ :=
    actual_cycle_has_positive_stock_shift q L threshold ha c hc p hp hReturn
  refine ⟨i,hi,hPositive,?_⟩
  intro t T H
  obtain ⟨n,hn,hWindow,hPhases⟩ :=
    actual_cycle_stock_phases q L threshold ha c hc p hp hReturn t T H
  refine ⟨n,hn,hWindow,?_⟩
  intro s k hsk
  have hPhase := hPhases s k hsk
  have hAffine := hPhase.2 i
  refine ⟨hPhase.1,hAffine,?_⟩
  intro hk
  have hkInt : (0 : Int)<(k : Int) := by omega
  have hProduct : (0 : Int)<(k : Int)*cycleStockShift c p i :=
    Int.mul_pos hkInt hPositive
  omega

#print axioms actual_rank_preserving_stock_step
#print axioms actual_cycle_stock_phases
#print axioms actual_cycle_has_positive_stock_shift
#print axioms actual_fixed_growing_stock_windows

end N152CarrySeparation.CarrySwitchOriginalActualStockCycle
