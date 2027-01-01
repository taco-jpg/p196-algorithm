import P196.CarrySwitchOriginalActualStockCycle

/-! Supplied realization and equal successor rank suffice for one exact stock
step. The list/vector reconstruction is unconditional. The two private
access adapters and the rank/affine argument are credited to native-qualified
ActualStockCycle124c and StockLineageb354. No cofinal ActualProfile premise,
new physical assumption or native execution is supplied here. -/
namespace N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep

open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The profile successor's label/vector representation reconstructs its
literal marked-list successor, without an actual-family hypothesis. -/
theorem profileSuccessor_markedPattern (c : Candidate) :
    markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2 =
      successor (markedPattern c.1.1 c.2) c.1.2.head? := by
  let ms := targetMarked c.1.1 c.1.2 c.2
  change markedPattern (ms.map Prod.fst)
    (fun i => (ms.getD i.val (0,none)).2)=ms
  apply List.ext_getElem
  · simp only [markedPattern,List.length_ofFn,List.length_map]
  · intro i hLeft hRight
    have hMap : i<(ms.map Prod.fst).length := by
      simpa only [List.length_map] using hRight
    simp only [markedPattern,List.getElem_ofFn]
    change ((ms.map Prod.fst)[i]'hMap,(ms.getD i (0,none)).2)=ms[i]'hRight
    rw [List.getElem_map,getD_at ms i (0,none) hRight]

/- Exact private access adapters from accepted ActualStockCycle124c.
They are copied because private names are not importable. -/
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

/-- The accepted affine stock step on the SAME supplied n/n+1 rows.
Only supplied reserve3 and equal successor rank are required beyond
original admissibility; the conclusion is the unchanged accepted step. -/
theorem supplied_rank_preserving_stock_step
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate)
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
  have hMarks :
      markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2 =
        successor (markedPattern c.1.1 c.2) c.1.2.head? :=
    profileSuccessor_markedPattern c
  have hStep := actual_stock_step_affine q L ha n
    (markedPattern c.1.1 c.2) c.1.2.head?
    (realizes_fits q L threshold c 3 n hReal)
    (realizes_center q L threshold c 3 n hReal) hRank
  rw [← hMarks] at hStep
  exact hStep

#print axioms profileSuccessor_markedPattern
#print axioms supplied_rank_preserving_stock_step

end N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep
