import P196.CarrySwitchOriginalActualFixedContacts
import P196.CarrySwitchOriginalContactQuotients

/-! Actual-profile contact quotients with one jointly retained initial phase
window. The existing phase-reserved construction and finite-color argument
are transported to actual-profile suppliers. The public generic reserve bound
is reused; no generic quotient arithmetic is reproved.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard35. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualContactQuotients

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
open N152CarrySeparation.CarrySwitchOriginalActualCycleGrowth
open N152CarrySeparation.CarrySwitchOriginalActualStockCycle
open N152CarrySeparation.CarrySwitchOriginalActualFirstContact
open N152CarrySeparation.CarrySwitchOriginalContactQuotients (fixed_contact_reserve_bound)

/- Three literal private adapters credited to ActualFixedContacts4043. -/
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

/-- Fixed contact colors with arbitrary initial phase reserve on the same n. -/
theorem actual_cofinal_phase_reserved_contacts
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
        (∀ j, j≤p →
          Realizes q L threshold (iterate profileSuccessor j c) H (n+j)) ∧
        (H : Int)≤actualStock q L c n t g := by
  obtain ⟨g,hg,hPositive⟩ :=
    actual_cycle_has_positive_stock_shift q L threshold ha c hc
      p hp hReturn
  let d := rank (markedPattern c.1.1 c.2)
  let R (r i : Nat) (v : Int) (K n : Nat) : Prop :=
    ∃ t : Nat,
      FixedContactCore q L threshold c p i0 g r i v n t ∧
      (∀ j, j≤p →
        Realizes q L threshold (iterate profileSuccessor j c) K (n+j)) ∧
      (K : Int)≤actualStock q L c n t g
  have hDown (r i : Nat) (v : Int) : Downward (R r i v) := by
    intro A B n hAB h
    obtain ⟨t,hCore,hInitial,hLarge⟩ := h
    refine ⟨t,hCore,?_,by omega⟩
    intro j hj
    exact realizes_downward q L threshold (iterate profileSuccessor j c)
      A B (n+j) hAB (hInitial j hj)
  have hUnion : Live (fun K n =>
      ∃ r ∈ List.range p, ∃ i ∈ List.range d,
        ∃ v ∈ ([1,2] : List Int), R r i v K n) := by
    intro K
    let S := K+2*p+3
    obtain ⟨n,hn,hWindow⟩ :=
      actual_profile_common_windows
        q L threshold ha c hc p K S
    have hInitial (j : Nat) (hj : j≤p) :
        Realizes q L threshold (iterate profileSuccessor j c) S (n+j) :=
      hWindow j hj
    have hAtZero : Realizes q L threshold c S n := by
      simpa only [iterate,Nat.add_zero] using hInitial 0 (by omega)
    have hStart : Realizes q L threshold c (2*p+3) n :=
      realizes_downward q L threshold c (2*p+3) S n
        (by dsimp [S]; omega) hAtZero
    obtain ⟨t,hpt,hHorizon,hBefore,hOne,hNotThree,hPhase,
        i,hi,hOneI,hTwoI,hNegativeI,hEquationI⟩ :=
      actual_first_reserve_loss_negative_contact q L threshold ha
        c hc p hp hReturn n i0 hNegative hStart
    have hGrowing := actual_first_contact_keeps_growing_stock
      q L threshold ha c hc p hp hReturn g hg hPositive S n t
        hInitial hBefore hOne
    have hiRank := contact_index_lt_rank q L threshold
      c p hp hReturn n t i hOne hi
    have hValueCases :
        actualStock q L c n t i=1 ∨ actualStock q L c n t i=2 := by
      omega
    have hValue : actualStock q L c n t i ∈ ([1,2] : List Int) := by
      simpa using hValueCases
    have hDistinct : i≠g := by
      intro he
      rw [he] at hNegativeI
      omega
    refine ⟨n,hn,t%p,List.mem_range.mpr (Nat.mod_lt t hp),
      i,List.mem_range.mpr hiRank,actualStock q L c n t i,hValue,
      t,?_,?_,?_⟩
    · exact ⟨hpt,hHorizon,hBefore,hOne,hNotThree,rfl,hPhase,
        hGrowing.1,hi,hDistinct,hOneI,hTwoI,hNegativeI,hEquationI,rfl⟩
    · intro j hj
      exact realizes_downward q L threshold (iterate profileSuccessor j c)
        K S (n+j) (by dsimp [S]; omega) (hInitial j hj)
    · have h := hGrowing.2
      dsimp [S] at h
      omega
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
  obtain ⟨n0,hn0,t0,hCore0,hInitial0,hLarge0⟩ := hLiveV 0
  rcases hCore0 with
    ⟨_,_,_,_,_,_,_,_,_,hNe,_,_,hNeg,_,_⟩
  refine ⟨g,r,i,v,hg,hPositive,
    List.mem_range.mp hr,List.mem_range.mp hi,hNe,hNeg,hVCases,?_⟩
  intro H T
  obtain ⟨n,hn,t,hCore,hInitial,hLarge⟩ := hLiveV (max H T)
  have hHT := Nat.le_max_left H T
  have hTN := Nat.le_max_right H T
  refine ⟨n,t,Nat.le_trans hTN hn,hCore,?_,by omega⟩
  intro j hj
  exact realizes_downward q L threshold (iterate profileSuccessor j c)
    H (max H T) (n+j) hHT (hInitial j hj)

/-- The same fixed colors support independent reserve, time and quotient requests. -/
theorem actual_cofinal_unbounded_contact_quotients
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
      ∀ H T Q : Nat, ∃ n t : Nat, T≤n ∧ Q<t/p ∧
        FixedContactCore q L threshold c p i0 g r i v n t ∧
        (∀ j, j≤p →
          Realizes q L threshold (iterate profileSuccessor j c) H (n+j)) ∧
        (H : Int)≤actualStock q L c n t g := by
  obtain ⟨g,r,i,v,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,hReserved⟩ :=
    actual_cofinal_phase_reserved_contacts q L threshold ha
      c hc p hp hReturn i0 hNegative
  refine ⟨g,r,i,v,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,?_⟩
  intro H T Q
  let D : Nat := (-cycleStockShift c p i).toNat
  have hD : (D : Int) = -cycleStockShift c p i := by
    exact Int.toNat_of_nonneg (by omega)
  let K := H+(Q+1)*D+3
  obtain ⟨n,t,hn,hCore,hInitial,hLarge⟩ := hReserved K T
  have hBound := fixed_contact_reserve_bound q L threshold c
    p i0 g r i v K n t hr hCore hInitial
  have hCast : (K : Int) = (H : Int)+((Q : Int)+1)*(D : Int)+3 := by
    rfl
  have hQuotient : Q<t/p := by
    apply Classical.byContradiction
    intro hNot
    have hSmall : ((t/p : Nat) : Int)≤(Q : Int) := by omega
    have hMultiply := Int.mul_le_mul_of_nonneg_right hSmall
      (show (0 : Int)≤-cycleStockShift c p i from by omega)
    rw [hCast,hD,Int.add_mul,Int.one_mul] at hBound
    omega
  have hHK : H≤K := by
    dsimp [K]
    omega
  refine ⟨n,t,hn,hQuotient,hCore,?_,by omega⟩
  intro j hj
  exact realizes_downward q L threshold (iterate profileSuccessor j c)
    H K (n+j) hHK (hInitial j hj)

#print axioms actual_cofinal_phase_reserved_contacts
#print axioms actual_cofinal_unbounded_contact_quotients

end N152CarrySeparation.CarrySwitchOriginalActualContactQuotients
