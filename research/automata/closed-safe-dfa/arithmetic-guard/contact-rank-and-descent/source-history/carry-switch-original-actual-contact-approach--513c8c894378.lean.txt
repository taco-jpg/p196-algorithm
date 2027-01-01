import P196.CarrySwitchOriginalActualContactQuotients

/-! Exact finite original-history approach for any actual cofinal full profile.
The supplied positive full return and exact first-contact witnesses are retained.
Only the strict-prefix and quotient suppliers change from the original donor.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard35. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualContactApproach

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
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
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

open N152CarrySeparation.CarrySwitchOriginalMixedContacts

open N152CarrySeparation.CarrySwitchOriginalFixedContacts

open N152CarrySeparation.CarrySwitchOriginalContactQuotients
open N152CarrySeparation.CarrySwitchOriginalActualContactQuotients
open N152CarrySeparation.CarrySwitchOriginalActualFirstContact

/- Two literal private adapters from OriginalContactApproach845def.
Their complete bodies remain unchanged; no new generic adapter claim. -/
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

/-- Every bounded backward period remains in the same original contact phase.
All ordered stock equations and the strict-before-contact reserve are retained. -/
theorem actual_supplied_contact_periodic_approach
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 g r i : Nat) (v : Int) (n t s : Nat)
    (hCore : FixedContactCore q L threshold c p i0 g r i v n t)
    (hs : p*s≤t) :
    iterate profileSuccessor (t-p*s) c=iterate profileSuccessor r c ∧
    (∀ j : Nat,
      actualStock q L c n (t-p*s) j+
        (s : Int)*cycleStockShift c p j=actualStock q L c n t j) ∧
    (0<s → Realizes q L threshold
      (iterate profileSuccessor r c) 3 (n+(t-p*s))) ∧
    (0<s → ∀ j : Nat,
      j<(stockLengths
        (markedPattern (iterate profileSuccessor t c).1.1
          (iterate profileSuccessor t c).2)
        (actualRuns q L (n+t))).length →
      (3 : Int)+(s : Int)*cycleStockShift c p j≤actualStock q L c n t j) ∧
    actualStock q L c n (t-p*s) i=v-(s : Int)*cycleStockShift c p i := by
  rcases hCore with
    ⟨_,_,hBefore,hOne,_,_,hPhase,_,_,_,_,_,_,_,hValue⟩
  have hJoin : (t-p*s)+p*s=t := by omega
  obtain ⟨hStepPhase,hStepStocks⟩ :=
    actual_supplied_strict_prefix_stock_phases q L threshold ha
      c hc p hp hReturn n t hBefore (t-p*s) s (by omega)
  rw [hJoin] at hStepPhase hStepStocks
  have hSame : iterate profileSuccessor (t-p*s) c=
      iterate profileSuccessor r c := hStepPhase.symm.trans hPhase
  have hLinear : ∀ j : Nat,
      actualStock q L c n (t-p*s) j+
        (s : Int)*cycleStockShift c p j=actualStock q L c n t j := by
    intro j
    exact (hStepStocks j).symm
  have hReserve : 0<s → Realizes q L threshold
      (iterate profileSuccessor r c) 3 (n+(t-p*s)) := by
    intro hPositive
    have hProduct : 0<p*s := Nat.mul_pos hp hPositive
    have hStrict : t-p*s<t := by omega
    simpa only [hSame] using hBefore (t-p*s) hStrict
  refine ⟨hSame,hLinear,hReserve,?_,?_⟩
  · intro hPositive j hj
    have hContactFit := realizes_fits q L threshold
      (iterate profileSuccessor t c) 1 (n+t) hOne
    have hBackReal : Realizes q L threshold
        (iterate profileSuccessor (t-p*s) c) 3 (n+(t-p*s)) := by
      simpa only [hSame] using hReserve hPositive
    have hBackFit := realizes_fits q L threshold
      (iterate profileSuccessor (t-p*s) c) 3 (n+(t-p*s)) hBackReal
    have hContactLength := stock_lengths_length 1
      (markedPattern (iterate profileSuccessor t c).1.1
        (iterate profileSuccessor t c).2)
      (actualRuns q L (n+t)) hContactFit
    have hBackLength := stock_lengths_length 3
      (markedPattern (iterate profileSuccessor (t-p*s) c).1.1
        (iterate profileSuccessor (t-p*s) c).2)
      (actualRuns q L (n+(t-p*s))) hBackFit
    have hjBack : j<(stockLengths
        (markedPattern (iterate profileSuccessor (t-p*s) c).1.1
          (iterate profileSuccessor (t-p*s) c).2)
        (actualRuns q L (n+(t-p*s)))).length := by
      rw [hBackLength]
      rw [hContactLength] at hj
      exact (congrArg
        (fun d : Candidate => j<rank (markedPattern d.1.1 d.2))
        hStepPhase).mp hj
    have hLowerNat := stock_lower_of_fits 3
      (markedPattern (iterate profileSuccessor (t-p*s) c).1.1
        (iterate profileSuccessor (t-p*s) c).2)
      (actualRuns q L (n+(t-p*s))) hBackFit j hjBack
    have hLower : (3 : Int)≤actualStock q L c n (t-p*s) j := by
      change (3 : Int)≤Int.ofNat ((stockLengths
        (markedPattern (iterate profileSuccessor (t-p*s) c).1.1
          (iterate profileSuccessor (t-p*s) c).2)
        (actualRuns q L (n+(t-p*s)))).getD j 0)
      exact Int.ofNat_le.mpr hLowerNat
    have hEquation := hLinear j
    omega
  · have hEquation := hLinear i
    rw [hValue] at hEquation
    omega

/-- The preceding same-phase stock was at least three.
Consequently shift -1 cannot first contact at length one. -/
theorem actual_first_contact_cycle_shift_obstruction
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 g r i : Nat) (v : Int) (n t : Nat)
    (hCore : FixedContactCore q L threshold c p i0 g r i v n t) :
    (3 : Int)≤v-cycleStockShift c p i ∧
    (cycleStockShift c p i = -1 → v=2) ∧
    (v=1 → cycleStockShift c p i≤-2) := by
  have hBack := actual_supplied_contact_periodic_approach q L threshold ha
    c hc p hp hReturn i0 g r i v n t 1 hCore
    (by simpa only [Nat.mul_one] using Nat.le_of_lt hCore.1)
  rcases hCore with ⟨_,_,_,_,_,_,_,_,hi,_,_,hTwo,_,_,hValue⟩
  rcases hBack with ⟨_,_,_,hLower,_⟩
  have hThree := hLower (by decide) i hi
  simp only [Int.one_mul] at hThree
  rw [hValue] at hThree
  have hV : v≤2 := by omega
  refine ⟨by omega,?_,?_⟩
  · intro hUnit
    omega
  · intro hOne
    omega

/-- Fixed original contact colors admit arbitrarily long finite backward
approaches. No single infinite actual history is extracted from these witnesses. -/
theorem actual_cofinal_finite_contact_approaches
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 : Nat) (hNegative : cycleStockShift c p i0<0) :
    ∃ g r i : Nat, ∃ v : Int,
      g<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p g ∧
      r<p ∧ i<rank (markedPattern c.1.1 c.2) ∧
      i≠g ∧ cycleStockShift c p i<0 ∧
      (v=1 ∨ v=2) ∧
      ((3 : Int)≤v-cycleStockShift c p i ∧
        (cycleStockShift c p i = -1 → v=2) ∧
        (v=1 → cycleStockShift c p i≤-2)) ∧
      ∀ H T Q : Nat, ∃ n t : Nat, T≤n ∧ Q<t/p ∧
        FixedContactCore q L threshold c p i0 g r i v n t ∧
        (∀ j, j≤p →
          Realizes q L threshold (iterate profileSuccessor j c) H (n+j)) ∧
        (H : Int)≤actualStock q L c n t g ∧
        ∀ s : Nat, s≤Q → p*s≤t ∧
          iterate profileSuccessor (t-p*s) c=iterate profileSuccessor r c ∧
          (∀ j : Nat,
            actualStock q L c n (t-p*s) j+
              (s : Int)*cycleStockShift c p j=actualStock q L c n t j) ∧
          (0<s → Realizes q L threshold
            (iterate profileSuccessor r c) 3 (n+(t-p*s))) ∧
          (0<s → ∀ j : Nat,
            j<(stockLengths
              (markedPattern (iterate profileSuccessor t c).1.1
                (iterate profileSuccessor t c).2)
              (actualRuns q L (n+t))).length →
            (3 : Int)+(s : Int)*cycleStockShift c p j≤actualStock q L c n t j) ∧
          actualStock q L c n (t-p*s) i=v-(s : Int)*cycleStockShift c p i := by
  obtain ⟨g,r,i,v,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,hCofinal⟩ :=
    actual_cofinal_unbounded_contact_quotients q L threshold ha
      c hc p hp hReturn i0 hNegative
  have hObstruction :
      (3 : Int)≤v-cycleStockShift c p i ∧
      (cycleStockShift c p i = -1 → v=2) ∧
      (v=1 → cycleStockShift c p i≤-2) := by
    obtain ⟨n,t,_,_,hCore,_,_⟩ := hCofinal 0 0 0
    exact actual_first_contact_cycle_shift_obstruction q L threshold ha
      c hc p hp hReturn i0 g r i v n t hCore
  refine ⟨g,r,i,v,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
    hObstruction,?_⟩
  intro H T Q
  obtain ⟨n,t,hn,hQuotient,hCore,hInitial,hLarge⟩ := hCofinal H T Q
  refine ⟨n,t,hn,hQuotient,hCore,hInitial,hLarge,?_⟩
  intro s hs
  have hSmall : s≤t/p := by omega
  have hMonotone := Nat.mul_le_mul_left p hSmall
  have hDivision : t%p+p*(t/p)=t := Nat.mod_add_div t p
  have hBound : p*s≤t := by omega
  exact ⟨hBound,actual_supplied_contact_periodic_approach q L threshold ha
    c hc p hp hReturn i0 g r i v n t s hCore hBound⟩

#print axioms actual_supplied_contact_periodic_approach
#print axioms actual_first_contact_cycle_shift_obstruction
#print axioms actual_cofinal_finite_contact_approaches

end N152CarrySeparation.CarrySwitchOriginalActualContactApproach
