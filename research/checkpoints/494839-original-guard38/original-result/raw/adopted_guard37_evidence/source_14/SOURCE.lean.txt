import P196.CarrySwitchOriginalActualStockCycle
import P196.CarrySwitchOriginalNondepletingTail

/-! An original nondepleting tail from an arbitrary actual full-profile cycle.
Admissibility, a positive exact full return and all-coordinate nonnegative
cycle shifts remain explicit. The supplied starting time is retained for every
future phase. No GreatestActual or low-support bound is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail

open PaperThreeRun
open MovingCorridorFlux (prefixSum)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalNondepletingTail
  (fits_upgrade_reserve original_realizes_step_with_reserve)
open N152CarrySeparation.CarrySwitchOriginalContactRank
  (candidateRank periodic_phase_rank)
open N152CarrySeparation.CarrySwitchOriginalContactStableRank
  (actual_profile_forward_rank)
open N152CarrySeparation.CarrySwitchOriginalActualStockCycle
  (actual_rank_preserving_stock_step actual_cycle_stock_phases)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- The following five private access/induction adapters are literal credited
copies from OriginalNondepletingTail f3cf77 (with its original StockLineage and
StockCycleReturns credits retained). Their inaccessible names are not imported.
Public fits_upgrade_reserve and original_realizes_step_with_reserve are reused
directly. The period-restoration and infinite-tail compositions below retain
the existing machinery, replacing only the stronger stock-step supplier. -/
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

private theorem stock_lower_of_fits (H : Nat) (ps : List MarkedRun)
    (rs : List Run) (h : Fits H ps rs) :
    ∀ i, i<(stockLengths ps rs).length →
      H≤(stockLengths ps rs).getD i 0 := by
  induction ps generalizing rs with
  | nil =>
      intro i hi
      simp only [stockLengths,List.length_nil] at hi
      omega
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          cases o with
          | none =>
              intro i hi
              cases i with
              | zero => exact h.2.1
              | succ i =>
                  exact ih rs h.2.2 i (by
                    simp only [stockLengths,List.length_cons] at hi
                    omega)
          | some v => exact ih rs h.2.2

private theorem realizes_change_reserve
    (q : Nat → Nat) (L threshold : Nat) (c : Candidate) (A H n : Nat)
    (h : Realizes q L threshold c A n)
    (hFit : Fits H (markedPattern c.1.1 c.2) (actualRuns q L n)) :
    Realizes q L threshold c H n := by
  refine ⟨h.1,?_⟩
  intro i
  have hi : i.val<(markedPattern c.1.1 c.2).length := by
    simpa only [markedPattern,List.length_ofFn] using i.isLt
  have hGet : (markedPattern c.1.1 c.2).getD i.val (0,none) =
      (c.1.1[i],c.2 i) := by
    rw [getD_at _ i.val (0,none) hi]
    simp only [markedPattern,List.getElem_ofFn] <;> rfl
  have hf := (fits_getD H (markedPattern c.1.1 c.2)
    (actualRuns q L n) hFit i.val hi).2
  rw [hGet] at hf
  exact hf

private theorem pointwise_period_window
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p n : Nat)
    (hStart : Realizes q L threshold c (2*p+3) n) :
    ∀ j, j≤p →
      Realizes q L threshold (iterate profileSuccessor j c)
        (2*p+3-2*j) (n+j) := by
  intro j
  induction j with
  | zero =>
      intro _
      simpa only [iterate,Nat.mul_zero,Nat.sub_zero,Nat.add_zero] using hStart
  | succ j ih =>
      intro hj
      have hCurrent := ih (by omega)
      have he : 2*p+3-2*j=(2*p+3-2*(j+1))+2 := by omega
      rw [he] at hCurrent
      have hNext := original_realizes_step_with_reserve q L threshold ha
        (iterate profileSuccessor j c) (2*p+3-2*(j+1)) (n+j)
        (by omega) hCurrent
      simpa only [iterate,Nat.add_assoc] using hNext

/-- Exact cycle translations on a supplied finite original window.
The starting time n is an input, so no new realizing row is selected. -/
theorem actual_supplied_window_stock_phases
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (n t : Nat)
    (hWindow : ∀ j, j≤t →
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) :
    ∀ s k, s+p*k≤t →
      iterate profileSuccessor (s+p*k) c=iterate profileSuccessor s c ∧
      ∀ i : Nat, actualStock q L c n (s+p*k) i =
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
  have hForward := actual_profile_forward_rank q L threshold ha c hc
  have hSum (j : Nat) (hj : j≤t) (i : Nat) :
      actualStock q L c n j i =
        actualStock q L c n 0 i+prefixSum (profileStockShift c i) j := by
    apply actual_stock_prefix q L c n t i ?_ j hj
    intro r hr
    have hRanks :
        candidateRank (profileSuccessor (iterate profileSuccessor r c)) =
          candidateRank (iterate profileSuccessor r c) := by
      simpa only [iterate] using (hStable (r+1)).trans (hStable r).symm
    have hStep := actual_rank_preserving_stock_step q L threshold ha
      (iterate profileSuccessor r c) (hForward r).1 hRanks (n+r)
      (hWindow r (by omega))
    simpa only [actualStock,profileStockShift,iterate,Nat.add_assoc]
      using hStep.2.2 i
  intro s k hsk
  refine ⟨profile_cycle_phase c p hReturn s k,?_⟩
  intro i
  have hEnd := hSum (s+p*k) hsk i
  have hStart := hSum s (by omega) i
  rw [cycle_prefix_formula c p hReturn s k i] at hEnd
  omega

/-- A complete period restores the original reserve at the supplied n+p
when every signed cycle translation is nonnegative. -/
theorem actual_supplied_period_restores_reserve
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    Realizes q L threshold c (2*p+3) (n+p) := by
  have hPeriod := pointwise_period_window q L threshold ha c p n hStart
  have hWindow (j : Nat) (hj : j≤p) :
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j) :=
    realizes_downward q L threshold (iterate profileSuccessor j c)
      3 (2*p+3-2*j) (n+j) (by omega) (hPeriod j hj)
  have hEnd : Realizes q L threshold c 3 (n+p) := by
    simpa only [hReturn] using hWindow p (Nat.le_refl p)
  have hInitial := realizes_fits q L threshold c (2*p+3) n hStart
  have hFinal := fits_downward 1 3 (by omega)
    (markedPattern c.1.1 c.2) (actualRuns q L (n+p))
    (realizes_fits q L threshold c 3 (n+p) hEnd)
  have hInitialLength := stock_lengths_length (2*p+3)
    (markedPattern c.1.1 c.2) (actualRuns q L n) hInitial
  have hFinalLength := stock_lengths_length 1
    (markedPattern c.1.1 c.2) (actualRuns q L (n+p)) hFinal
  have hRestored : Fits (2*p+3) (markedPattern c.1.1 c.2)
      (actualRuns q L (n+p)) := by
    apply fits_upgrade_reserve (2*p+3) (markedPattern c.1.1 c.2)
      (actualRuns q L (n+p)) hFinal
    intro i hi
    have hiInitial : i<(stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).length := by omega
    have hLower := stock_lower_of_fits (2*p+3)
      (markedPattern c.1.1 c.2) (actualRuns q L n) hInitial i hiInitial
    have hOnce := (actual_supplied_window_stock_phases q L threshold ha
      c hc p hp hReturn n p hWindow 0 1 (by omega)).2 i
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
    have hd := hNonnegative i
    omega
  exact realizes_change_reserve q L threshold c 3 (2*p+3) (n+p)
    hEnd hRestored

/-- One supplied original row supports all future periods and phases.
All stock identities keep that same starting n. -/
theorem actual_supplied_nondepleting_tail
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
    (∀ j : Nat,
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
    (∀ s k i : Nat,
      actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i) := by
  have hStarts (k : Nat) :
      Realizes q L threshold c (2*p+3) (n+p*k) := by
    induction k with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using hStart
    | succ k ih =>
        have hNext := actual_supplied_period_restores_reserve q L threshold ha
          c hc p hp hReturn hNonnegative (n+p*k) ih
        simpa only [Nat.mul_succ,Nat.add_assoc] using hNext
  have hBlocks (k s : Nat) (hs : s≤p) :
      Realizes q L threshold (iterate profileSuccessor s c) 3 (n+p*k+s) :=
    realizes_downward q L threshold (iterate profileSuccessor s c)
      3 (2*p+3-2*s) (n+p*k+s) (by omega)
      (pointwise_period_window q L threshold ha c p (n+p*k) (hStarts k) s hs)
  have hTail (j : Nat) :
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j) := by
    let k := j/p
    let s := j%p
    have hs : s≤p := Nat.le_of_lt (Nat.mod_lt j hp)
    have hDecomp : s+p*k=j := Nat.mod_add_div j p
    have hPhase : iterate profileSuccessor j c =
        iterate profileSuccessor s c := by
      simpa only [hDecomp] using profile_cycle_phase c p hReturn s k
    have hTime : n+p*k+s=n+j := by omega
    have hActual := hBlocks k s hs
    rw [hTime] at hActual
    rw [hPhase]
    exact hActual
  refine ⟨hStarts,hTail,?_⟩
  intro s k i
  exact (actual_supplied_window_stock_phases q L threshold ha c hc p hp hReturn
    n (s+p*k) (fun j _ => hTail j) s k (Nat.le_refl (s+p*k))).2 i

/-- Every late-time request admits one genuine infinite original tail.
The sign condition is a premise; it is not inferred from a positive coordinate. -/
theorem actual_nondepleting_tail
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i) :
    ∀ T : Nat, ∃ n : Nat, T≤n ∧
      (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
      (∀ j : Nat,
        FoldedDecimal.Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
        Reduced (actualRuns q L (n+j)) ∧
        expand (actualRuns q L (n+j))=
          halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
      (∀ j : Nat,
        rows q L (n+(j+1))=
          FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        fullWidth q L (n+(j+1))=
          FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
      (∀ s k i : Nat,
        actualStock q L c n (s+p*k) i =
          actualStock q L c n s i+(k : Int)*cycleStockShift c p i) := by
  intro T
  obtain ⟨n,hn,hWindow,_⟩ :=
    actual_cycle_stock_phases q L threshold ha c hc p hp hReturn 0 T (2*p+3)
  have hStart : Realizes q L threshold c (2*p+3) n := by
    simpa only [iterate,Nat.add_zero] using hWindow 0 (Nat.le_refl 0)
  obtain ⟨hAnchors,hTail,hStocks⟩ := actual_supplied_nondepleting_tail
    q L threshold ha c hc p hp hReturn hNonnegative n hStart
  refine ⟨n,hn,
    hAnchors,?_,?_,hStocks⟩
  · intro j
    have hRuns :=
      reducedRuns_spec (halfWord (rows q L (n+j)) (fullWidth q L (n+j)))
    exact ⟨(original_row_bounds q L ha (n+j)).1,
      hRuns.1,hRuns.2,hTail j⟩
  · intro j
    have hTime : n+(j+1)=(n+j)+1 := by omega
    rw [hTime]
    exact ⟨rfl,rfl⟩

#print axioms actual_supplied_window_stock_phases
#print axioms actual_supplied_period_restores_reserve
#print axioms actual_supplied_nondepleting_tail
#print axioms actual_nondepleting_tail

end N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail
