import P196.CarrySwitchOriginalActualNondepletingTail
import P196.CarrySwitchOriginalContactForward

/-! A finite original-period certificate for nondepletion.

Every tested stock belongs to the SAME supplied original rows n and n+p.
The full Candidate return retains all finite coordinates and the true center.
Only the finitely many entries of the initial ordered-stock list are tested.
ActualProfile, positive period, full return and starting reserve remain explicit.
No dominating return, cap recurrence, accepted edit or literal196 certificate
is asserted to exist. Existing forward-window, affine-phase and tail theorems
are reused; no reserve or affine induction is copied.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard38. -/
namespace N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate

open N152CarrySeparation.CarrySwitchPhysicalEvolution
  (rows fullWidth)
open N152CarrySeparation.CarrySwitchMaximalRuns (actualRuns)
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
  (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity
  (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage (stockLengths)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (actualStock cycleStockShift)
open N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail
  (actual_supplied_window_stock_phases actual_supplied_nondepleting_tail)
open N152CarrySeparation.CarrySwitchOriginalContactForward
  (supplied_reserve_forward_window)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Finite coordinatewise dominance on one supplied actual full period is
equivalent to all signed cycle shifts being nonnegative. Default stock entries
outside the initial finite list impose no additional test. -/
theorem actual_period_dominance_iff_nonnegative
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ i : Nat,
      i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length →
      actualStock q L c n 0 i≤actualStock q L c n p i) ↔
    (∀ i : Nat, 0≤cycleStockShift c p i) := by
  have hReserve : max (3 : Nat) 1+2*p=2*p+3 := by
    change 3+2*p=2*p+3
    exact Nat.add_comm 3 (2*p)
  have hWindow :
      ∀ j, j≤p →
        Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j) :=
    supplied_reserve_forward_window q L threshold ha c 3 p n
      (by simpa only [hReserve] using hStart)
  have hEndpoint (i : Nat) :
      actualStock q L c n p i =
        actualStock q L c n 0 i+cycleStockShift c p i := by
    have h := (actual_supplied_window_stock_phases
      q L threshold ha c hc p hp hReturn n p hWindow
      0 1 (by omega)).2 i
    simpa only [Nat.mul_one,Nat.zero_add,Int.one_mul] using h
  constructor
  · intro hDominates i
    have hLe : actualStock q L c n 0 i≤actualStock q L c n p i := by
      by_cases hi :
          i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length
      · exact hDominates i hi
      · have hZero : actualStock q L c n 0 i=0 := by
          change Int.ofNat ((stockLengths (markedPattern c.1.1 c.2)
            (actualRuns q L n)).getD i 0)=0
          rw [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_neg hi]
          rfl
        rw [hZero]
        unfold actualStock
        exact Int.ofNat_nonneg _
    have hStep := hEndpoint i
    omega
  · intro hNonnegative i _
    have hStep := hEndpoint i
    have hShift := hNonnegative i
    omega

/-- A complete finite dominance certificate supplies the infinite original
nondepleting tail at the SAME input n. The signs are derived, while the exact
period anchors, every phase realization and every affine stock identity are
returned from the already-qualified supplied-tail theorem. -/
theorem actual_dominating_period_nondepleting_tail
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hDominates : ∀ i : Nat,
      i<(stockLengths (markedPattern c.1.1 c.2) (actualRuns q L n)).length →
      actualStock q L c n 0 i≤actualStock q L c n p i) :
    (∀ i : Nat, 0≤cycleStockShift c p i) ∧
    (∀ k : Nat, Realizes q L threshold c (2*p+3) (n+p*k)) ∧
    (∀ j : Nat,
      Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)) ∧
    (∀ s k i : Nat,
      actualStock q L c n (s+p*k) i =
        actualStock q L c n s i+(k : Int)*cycleStockShift c p i) := by
  have hNonnegative := (actual_period_dominance_iff_nonnegative
    q L threshold ha c hc p hp hReturn n hStart).mp hDominates
  exact ⟨hNonnegative,
    actual_supplied_nondepleting_tail q L threshold ha
      c hc p hp hReturn hNonnegative n hStart⟩

#print axioms actual_period_dominance_iff_nonnegative
#print axioms actual_dominating_period_nondepleting_tail

end N152CarrySeparation.CarrySwitchOriginalFinitePeriodCertificate
