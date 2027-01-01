import P196.CarrySwitchOriginalFirstContact
import P196.CarrySwitchPositiveStockCycle

/-! Cofinal actual first contacts retain an arbitrarily large growing stock.
The positive coordinate is fixed before the reserve and late-time requests.
Every witness uses one actual start n throughout its initial common period,
strict prefix and literal first reserve3 failure. No following cap, renewal,
global low-switch bound or P196 conclusion is asserted.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchOriginalMixedContacts

open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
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
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalFirstReserveLoss
open N152CarrySeparation.CarrySwitchOriginalFirstContact
open N152CarrySeparation.CarrySwitchPositiveStockCycle
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- The next four private adapters are literal credited copies from
FirstContact0b866185. They adapt existing original realization and rank
contracts; no new provider proof or prefix/stride algebra is claimed. -/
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
    rw [hGet]
    refine ⟨?_,hFit ⟨i,hiP⟩⟩
    have hh := congrArg (fun xs : List Nat => xs.getD i 0) hControl.2.1
    rw [getD_at _ i 0 hiMap,getD_at _ i 0 hiP,List.getElem_map] at hh
    rw [getD_at _ i (0,0) hiR]
    exact hh.symm

private theorem greatest_successor
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) :
    GreatestActual q L threshold (profileSuccessor c) := by
  obtain ⟨N,points,hN,hInjective,hRange,hPositive,hOutgoing,hRestricted,hEdges,hPeriods⟩ :=
    N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity.original_periodic_profile_family
      q L B threshold ha hLow
  obtain ⟨i,hi⟩ := (hRange c).mpr hc
  obtain ⟨j,hj⟩ := hOutgoing i
  apply (hRange (profileSuccessor c)).mp
  exact ⟨j,hj.symm.trans (congrArg profileSuccessor hi)⟩

private theorem greatest_iterate
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) (j : Nat) :
    GreatestActual q L threshold (iterate profileSuccessor j c) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
      exact greatest_successor q L B threshold ha hLow
        (iterate profileSuccessor j c) ih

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

private theorem greatest_marked_rank_eq
    (q : Nat → Nat) (L threshold : Nat) (c d : Candidate)
    (hc : GreatestActual q L threshold c)
    (hd : GreatestActual q L threshold d) :
    rank (markedPattern d.1.1 d.2)=rank (markedPattern c.1.1 c.2) := by
  have hRanks :
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank d =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c :=
    Nat.le_antisymm (hc.2 _ hd.1) (hd.2 _ hc.1)
  have hC : rank (markedPattern c.1.1 c.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c := by
    simpa only [markedPattern,
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank] using
      rank_ofFn c.1.1.length (fun i => (c.1.1[i],c.2 i))
  have hD : rank (markedPattern d.1.1 d.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank d := by
    simpa only [markedPattern,
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank] using
      rank_ofFn d.1.1.length (fun i => (d.1.1[i],d.2 i))
  exact hD.trans (hRanks.trans hC.symm)

private theorem greatest_realized_stock_lower
    (q : Nat → Nat) (L threshold : Nat) (c d : Candidate)
    (hc : GreatestActual q L threshold c)
    (hd : GreatestActual q L threshold d) (H n i : Nat)
    (hReal : Realizes q L threshold d H n)
    (hi : i<rank (markedPattern c.1.1 c.2)) :
    i<(stockLengths (markedPattern d.1.1 d.2) (actualRuns q L n)).length ∧
    (H : Int)≤Int.ofNat
      ((stockLengths (markedPattern d.1.1 d.2) (actualRuns q L n)).getD i 0) := by
  have hFit := realizes_fits q L threshold d H n hReal
  have hLength := stock_lengths_length H
    (markedPattern d.1.1 d.2) (actualRuns q L n) hFit
  have hRank := greatest_marked_rank_eq q L threshold c d hc hd
  have hiActual :
      i<(stockLengths (markedPattern d.1.1 d.2) (actualRuns q L n)).length := by
    rw [hLength,hRank]
    exact hi
  have hLower := stock_lower_of_fits H
    (markedPattern d.1.1 d.2) (actualRuns q L n) hFit i hiActual
  exact ⟨hiActual,by omega⟩

/-- A fixed positive cycle coordinate retains the supplied initial-period
reserve at the final row of any strict reserve3 prefix. The terminal row
needs only reserve1, so this applies at the actual first contact. -/
theorem original_first_contact_keeps_growing_stock
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ r, threshold≤r →
      (transitionSupport (halfWidth q L r) (low q L r)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (g : Nat) (hg : g<rank (markedPattern c.1.1 c.2))
    (hPositive : 0<cycleStockShift c p g)
    (H n t : Nat)
    (hInitial : ∀ r, r≤p →
      Realizes q L threshold (iterate profileSuccessor r c) H (n+r))
    (hBefore : ∀ r, r<t →
      Realizes q L threshold (iterate profileSuccessor r c) 3 (n+r))
    (hOne : Realizes q L threshold (iterate profileSuccessor t c) 1 (n+t)) :
    g<(stockLengths
      (markedPattern (iterate profileSuccessor t c).1.1
        (iterate profileSuccessor t c).2)
      (actualRuns q L (n+t))).length ∧
    (H : Int)≤actualStock q L c n t g := by
  have hRemainder : t%p<p := Nat.mod_lt t hp
  have hDecomp : t%p+p*(t/p)=t := Nat.mod_add_div t p
  have hPhaseGreatest := greatest_iterate q L B threshold ha hLow c hc (t%p)
  have hEndGreatest := greatest_iterate q L B threshold ha hLow c hc t
  have hPhaseLower := (greatest_realized_stock_lower q L threshold c
    (iterate profileSuccessor (t%p) c) hc hPhaseGreatest H (n+t%p) g
    (hInitial (t%p) (by omega)) hg).2
  have hEndIndex := (greatest_realized_stock_lower q L threshold c
    (iterate profileSuccessor t c) hc hEndGreatest 1 (n+t) g hOne hg).1
  have hPhaseBound : (H : Int)≤actualStock q L c n (t%p) g := by
    exact hPhaseLower
  have hEquation :
      actualStock q L c n t g =
        actualStock q L c n (t%p) g+
          ((t/p : Nat) : Int)*cycleStockShift c p g := by
    have h := (supplied_strict_prefix_stock_phases q L B threshold ha hLow
      c hc p hReturn n t hBefore (t%p) (t/p) (by omega)).2 g
    simpa only [hDecomp] using h
  have hProduct : (0 : Int)≤
      ((t/p : Nat) : Int)*cycleStockShift c p g := by
    have h := Int.mul_le_mul_of_nonneg_left
      (show (0 : Int)≤cycleStockShift c p g by omega)
      (show (0 : Int)≤((t/p : Nat) : Int) by omega)
    simpa only [Int.mul_zero] using h
  exact ⟨hEndIndex,by omega⟩

/-- If a returning greatest profile has a negative cycle coordinate,
one fixed positive coordinate survives arbitrarily large at cofinally
late actual first contacts. The short coordinate may depend on H,T,
but is in range, distinct from the growing one, and has negative shift. -/
theorem original_cofinal_mixed_first_contacts
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ r, threshold≤r →
      (transitionSupport (halfWidth q L r) (low q L r)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 : Nat) (hNegative : cycleStockShift c p i0<0) :
    ∃ g : Nat, g<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p g ∧
      ∀ H T : Nat, ∃ n t : Nat,
        T≤n ∧ p<t ∧ t≤reserveLossHorizon q L c n p i0 ∧
        (∀ r, r<t →
          Realizes q L threshold (iterate profileSuccessor r c) 3 (n+r)) ∧
        Realizes q L threshold (iterate profileSuccessor t c) 1 (n+t) ∧
        ¬ Realizes q L threshold (iterate profileSuccessor t c) 3 (n+t) ∧
        iterate profileSuccessor t c=iterate profileSuccessor (t%p) c ∧
        g<(stockLengths
          (markedPattern (iterate profileSuccessor t c).1.1
            (iterate profileSuccessor t c).2)
          (actualRuns q L (n+t))).length ∧
        (H : Int)≤actualStock q L c n t g ∧
        ∃ i : Nat,
          i<(stockLengths
            (markedPattern (iterate profileSuccessor t c).1.1
              (iterate profileSuccessor t c).2)
            (actualRuns q L (n+t))).length ∧
          i≠g ∧
          1≤actualStock q L c n t i ∧ actualStock q L c n t i≤2 ∧
          cycleStockShift c p i<0 ∧
          actualStock q L c n t i =
            actualStock q L c n (t%p) i+
              ((t/p : Nat) : Int)*cycleStockShift c p i := by
  obtain ⟨g,hg,hPositive⟩ :=
    profile_cycle_has_positive_stock_shift q L B threshold ha hLow c hc
      p hp hReturn
  refine ⟨g,hg,hPositive,?_⟩
  intro H T
  let R := H+2*p+3
  obtain ⟨n,hn,hRows,hSteps⟩ :=
    N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity.original_common_window_witness
      q L B threshold ha hLow c hc p T R
  have hInitial (r : Nat) (hr : r≤p) :
      Realizes q L threshold (iterate profileSuccessor r c) R (n+r) :=
    (hRows r hr).2.2.2
  have hAtZero : Realizes q L threshold c R n := by
    simpa only [iterate,Nat.add_zero] using hInitial 0 (by omega)
  have hStart : Realizes q L threshold c (2*p+3) n :=
    realizes_downward q L threshold c (2*p+3) R n (by dsimp [R]; omega) hAtZero
  obtain ⟨t,hpt,hHorizon,hBefore,hOne,hNotThree,hPhase,
      i,hi,hOneI,hTwoI,hNegativeI,hEquationI⟩ :=
    original_first_reserve_loss_negative_contact q L B threshold ha hLow
      c hc p hp hReturn n i0 hNegative hStart
  have hGrowing := original_first_contact_keeps_growing_stock
    q L B threshold ha hLow c hc p hp hReturn g hg hPositive R n t
      hInitial hBefore hOne
  have hLarge : (H : Int)≤actualStock q L c n t g := by
    have h := hGrowing.2
    dsimp [R] at h
    omega
  have hDistinct : i≠g := by
    intro he
    rw [he] at hNegativeI
    omega
  exact ⟨n,t,hn,hpt,hHorizon,hBefore,hOne,hNotThree,hPhase,
    hGrowing.1,hLarge,i,hi,hDistinct,hOneI,hTwoI,hNegativeI,hEquationI⟩

#print axioms original_first_contact_keeps_growing_stock
#print axioms original_cofinal_mixed_first_contacts

end N152CarrySeparation.CarrySwitchOriginalMixedContacts
