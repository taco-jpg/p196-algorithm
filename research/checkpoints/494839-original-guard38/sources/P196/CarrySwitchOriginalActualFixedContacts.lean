import P196.CarrySwitchOriginalActualMixedContacts
import P196.CarrySwitchOriginalFixedContacts

/-! Fixed finite contact colors for one cofinal actual profile with a supplied
positive full Candidate return and a negative stock timer.
The public FixedContactCore is reused unchanged. The original finite-choice
argument retains the same n,t and all endpoint coordinates. No greatest-rank
premise, low-support bound, following cap or renewed return is asserted.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchOriginalActualFixedContacts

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
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open N152CarrySeparation.CarrySwitchOriginalActualMixedContacts
open N152CarrySeparation.CarrySwitchOriginalFixedContacts (FixedContactCore)
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank periodic_phase_rank)

/- Literal private adapter credited to OriginalFixedContacts cc5d691b. -/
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

/- Literal private period/rank adapter credited to ActualMixedContacts647931. -/
private theorem periodic_marked_rank_eq
    (c : Candidate) (p j : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c) :
    rank (markedPattern (iterate profileSuccessor j c).1.1
      (iterate profileSuccessor j c).2)=rank (markedPattern c.1.1 c.2) := by
  have hRemainder : j%p<p := Nat.mod_lt j hp
  have hDecomp : j%p+p*(j/p)=j := Nat.mod_add_div j p
  have hPhase : iterate profileSuccessor j c =
      iterate profileSuccessor (j%p) c := by
    simpa only [hDecomp] using profile_cycle_phase c p hReturn (j%p) (j/p)
  have hRanks : candidateRank (iterate profileSuccessor j c)=candidateRank c := by
    rw [hPhase]
    exact periodic_phase_rank c p (j%p) hReturn (by omega)
  have hC : rank (markedPattern c.1.1 c.2)=candidateRank c := by
    simpa only [markedPattern,candidateRank,
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank] using
      rank_ofFn c.1.1.length (fun i => (c.1.1[i],c.2 i))
  have hD :
      rank (markedPattern (iterate profileSuccessor j c).1.1
        (iterate profileSuccessor j c).2) =
      candidateRank (iterate profileSuccessor j c) := by
    simpa only [markedPattern,candidateRank,
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank] using
      rank_ofFn (iterate profileSuccessor j c).1.1.length
        (fun i => ((iterate profileSuccessor j c).1.1[i],
          (iterate profileSuccessor j c).2 i))
  exact hD.trans (hRanks.trans hC.symm)

/- Original fixed-contact index adapter, using the supplied full period
instead of the old greatest-rank orbit argument. -/
private theorem contact_index_lt_rank
    (q : Nat → Nat) (L threshold : Nat) (c : Candidate)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (n t i : Nat)
    (hOne : Realizes q L threshold (iterate profileSuccessor t c) 1 (n+t))
    (hi : i<(stockLengths
      (markedPattern (iterate profileSuccessor t c).1.1
        (iterate profileSuccessor t c).2)
      (actualRuns q L (n+t))).length) :
    i<rank (markedPattern c.1.1 c.2) := by
  have hFit := realizes_fits q L threshold
    (iterate profileSuccessor t c) 1 (n+t) hOne
  have hLength := stock_lengths_length 1
    (markedPattern (iterate profileSuccessor t c).1.1
      (iterate profileSuccessor t c).2)
    (actualRuns q L (n+t)) hFit
  have hRank := periodic_marked_rank_eq c p t hp hReturn
  rw [hLength,hRank] at hi
  exact hi

/-- One positive stock, one phase, one short ordered-stock index and one
literal value1 or2 are fixed before all reserve and time requests. All
returned contacts retain the original public FixedContactCore on the same n,t. -/
theorem actual_cofinal_fixed_contacts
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
      ∀ H T : Nat, ∃ n t : Nat, T≤n ∧
        FixedContactCore q L threshold c p i0 g r i v n t ∧
        (H : Int)≤actualStock q L c n t g := by
  obtain ⟨g,hg,hPositive,hMixed⟩ :=
    actual_cofinal_mixed_first_contacts q L threshold ha
      c hc p hp hReturn i0 hNegative
  let d := rank (markedPattern c.1.1 c.2)
  let R (r i : Nat) (v : Int) (K n : Nat) : Prop :=
    ∃ t : Nat,
      FixedContactCore q L threshold c p i0 g r i v n t ∧
      (K : Int)≤actualStock q L c n t g
  have hDown (r i : Nat) (v : Int) : Downward (R r i v) := by
    intro A B n hAB h
    obtain ⟨t,hCore,hLarge⟩ := h
    exact ⟨t,hCore,by omega⟩
  have hUnion : Live (fun K n =>
      ∃ r ∈ List.range p, ∃ i ∈ List.range d,
        ∃ v ∈ ([1,2] : List Int), R r i v K n) := by
    intro K
    obtain ⟨n,t,hn,hpt,hHorizon,hBefore,hOne,hNotThree,hPhase,
        hgActual,hLarge,i,hi,hDistinct,hOneI,hTwoI,hNegI,hEquation⟩ :=
      hMixed K K
    have hiRank := contact_index_lt_rank q L threshold
      c p hp hReturn n t i hOne hi
    have hValueCases :
        actualStock q L c n t i=1 ∨ actualStock q L c n t i=2 := by
      omega
    have hValue : actualStock q L c n t i ∈ ([1,2] : List Int) := by
      simpa using hValueCases
    refine ⟨n,hn,t%p,List.mem_range.mpr (Nat.mod_lt t hp),
      i,List.mem_range.mpr hiRank,actualStock q L c n t i,hValue,t,?_,hLarge⟩
    exact ⟨hpt,hHorizon,hBefore,hOne,hNotThree,rfl,hPhase,
      hgActual,hi,hDistinct,hOneI,hTwoI,hNegI,hEquation,rfl⟩
  have hDownPhase (r : Nat) :
      Downward (fun K n =>
        ∃ i ∈ List.range d,
          ∃ v ∈ ([1,2] : List Int), R r i v K n) := by
    intro A B n hAB h
    obtain ⟨i,hi,v,hv,hR⟩ := h
    exact ⟨i,hi,v,hv,hDown r i v A B n hAB hR⟩
  obtain ⟨r,hr,hLiveR⟩ :=
    live_finite_choice (List.range p)
      (fun r K n =>
        ∃ i ∈ List.range d,
          ∃ v ∈ ([1,2] : List Int), R r i v K n)
      hDownPhase hUnion
  have hDownIndex (i : Nat) :
      Downward (fun K n =>
        ∃ v ∈ ([1,2] : List Int), R r i v K n) := by
    intro A B n hAB h
    obtain ⟨v,hv,hR⟩ := h
    exact ⟨v,hv,hDown r i v A B n hAB hR⟩
  obtain ⟨i,hi,hLiveI⟩ :=
    live_finite_choice (List.range d)
      (fun i K n =>
        ∃ v ∈ ([1,2] : List Int), R r i v K n)
      hDownIndex hLiveR
  obtain ⟨v,hv,hLiveV⟩ :=
    live_finite_choice ([1,2] : List Int)
      (fun v K n => R r i v K n)
      (fun v => hDown r i v) hLiveI
  have hVCases : v=1 ∨ v=2 := by
    simpa using hv
  obtain ⟨n0,hn0,t0,hCore0,hLarge0⟩ := hLiveV 0
  rcases hCore0 with
    ⟨_,_,_,_,_,_,_,_,_,hNe,_,_,hNeg,_,_⟩
  refine ⟨g,r,i,v,hg,hPositive,
    List.mem_range.mp hr,List.mem_range.mp hi,hNe,hNeg,hVCases,?_⟩
  intro H T
  obtain ⟨n,hn,t,hCore,hLarge⟩ := hLiveV (max H T)
  have hHT := Nat.le_max_left H T
  have hTN := Nat.le_max_right H T
  exact ⟨n,t,Nat.le_trans hTN hn,hCore,by omega⟩

#print axioms actual_cofinal_fixed_contacts

end N152CarrySeparation.CarrySwitchOriginalActualFixedContacts
