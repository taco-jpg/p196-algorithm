import P196.CarrySwitchOriginalStockMass
import P196.CarrySwitchStockCycleReturns

/-! A fixed growing coordinate of an actual profile cycle.
The coordinate is chosen before the duration, lower time bound and reserve.
Every window is still finite and may start at a different actual row.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchPositiveStockCycle

open PaperThreeRun
open N152CarrySeparation.CarrySwitchProfileFragments (rank)
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns)
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (CommonWindow)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage (stockLengths)
open N152CarrySeparation.CarrySwitchOriginalStockMass
open N152CarrySeparation.CarrySwitchStockCycleReturns
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The exact cycle translation has a positive coordinate.
A single supplied actual common window identifies that coordinate; the
translation itself depends only on the complete profile and period. -/
theorem profile_cycle_has_positive_stock_shift
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c) :
    ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p i := by
  obtain ⟨n,hn,hRows,hSteps,hPhases⟩ :=
    original_common_window_stock_phases q L B threshold ha hLow
      c hc p hReturn p 0 3
  have hWindow : CommonWindow q L threshold profileSuccessor c p 3 n :=
    fun j hj => (hRows j hj).2.2.2
  obtain ⟨i,hi,hGrow⟩ := common_window_period_some_stock_grows
    q L B threshold ha hLow c hc p 3 n hp hWindow hReturn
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
  exact ⟨i,hi,by omega⟩

/-- One profile period and one positive stock coordinate work for every
requested finite duration, late start and reserve. The returned row n is
chosen only after those requests; all phases belong to that same actual
window, and its original nextColumns/nextWidth equations are retained. -/
theorem original_fixed_growing_stock_windows
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) :
    ∃ p, 0<p ∧ iterate profileSuccessor p c=c ∧
      ∃ i : Nat, i<rank (markedPattern c.1.1 c.2) ∧
        0<cycleStockShift c p i ∧
        ∀ t T H, ∃ n, T≤n ∧
          CommonWindow q L threshold profileSuccessor c t H n ∧
          (∀ j, j<t →
            rows q L (n+(j+1)) =
              FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
            fullWidth q L (n+(j+1)) =
              FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
          (∀ s k, s+p*k≤t →
            iterate profileSuccessor (s+p*k) c = iterate profileSuccessor s c ∧
            actualStock q L c n (s+p*k) i =
              actualStock q L c n s i+(k : Int)*cycleStockShift c p i ∧
            (0<k → actualStock q L c n s i <
              actualStock q L c n (s+p*k) i)) := by
  obtain ⟨p,hp,hReturn,hWindows⟩ :=
    original_periodic_stock_windows q L B threshold ha hLow c hc
  obtain ⟨i,hi,hPositive⟩ :=
    profile_cycle_has_positive_stock_shift q L B threshold ha hLow
      c hc p hp hReturn
  refine ⟨p,hp,hReturn,i,hi,hPositive,?_⟩
  intro t T H
  obtain ⟨n,hn,hRows,hSteps,hPhases⟩ := hWindows t T H
  refine ⟨n,hn,(fun j hj => (hRows j hj).2.2.2),hSteps,?_⟩
  intro s k hsk
  have hPhase := hPhases s k hsk
  have hAffine := hPhase.2 i
  refine ⟨hPhase.1,hAffine,?_⟩
  intro hk
  have hkInt : (0 : Int)<(k : Int) := by omega
  have hProduct : (0 : Int)<(k : Int)*cycleStockShift c p i :=
    Int.mul_pos hkInt hPositive
  omega

#print axioms profile_cycle_has_positive_stock_shift
#print axioms original_fixed_growing_stock_windows

end N152CarrySeparation.CarrySwitchPositiveStockCycle
