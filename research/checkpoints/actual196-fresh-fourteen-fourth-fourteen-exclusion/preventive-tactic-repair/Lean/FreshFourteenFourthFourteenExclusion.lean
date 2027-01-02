import P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth
import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound

/-!
SOURCE_ONLY_UNCOMPILED.
The whole supplied second-earlier record is retained first.
The fourth coefficient14 is excluded from both retained source-third
profiles by a complete original four-column rank certificate.
No age, room, canonical row or backward path is added as a caller premise.
The early finite check only discharges applicability of the all-time
canonical ancestry theorem; it is not a finite substitute for exclusion.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open SevenColumn SevenColumn.Certificate
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem early_no_fourteen : ∀ t : Fin 12, ActualHead t.val≠14 := by
  decide

theorem supplied_fresh_fourteen_fourth_ne_fourteen
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenSecondPreviousData b s r W ∧ ActualColumns b 3≠14 := by
  have held := supplied_fresh_fourteen_second_previous b s r W supplied history
  have headActual : ActualHead b=14 := supplied.1.2.1
  have late : 12≤b := by
    apply Classical.byContradiction
    intro earlier
    exact (early_no_fourteen ⟨b,by omega⟩) headActual
  obtain ⟨d,e,f,core,columnsD,_columnsE,_columnsF,_widthBE,_widthEU,
    roomB,_roomU,_uSecond,_uCases,_uHigh,_uLow,a,n,z,aBit,_nBit,_zBit,
    aWord,_eWord,_uWord,_flatTrace,_growTrace,_priorCut,_followingCut,
    _lowerCut,_uTwo,_lastReverse⟩ := supplied.2.2.2.2
  have canonical : Canonical (orbit 196 b) d (ActualWidth b) := core.1.1
  have headZero : ActualColumns b 0=14 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) aWord
  have headOne : ActualColumns b 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) aWord
  have headTwo : ActualColumns b 2=2+9*a :=
    congrArg (fun xs : List Nat => xs.getD 2 0) aWord
  refine ⟨held,?_⟩
  intro fourth
  have word : wordPrefix (columnSum d (ActualWidth b)) 4=[14,3,2+9*a,14] := by
    change [columnSum d (ActualWidth b) 0,columnSum d (ActualWidth b) 1,
      columnSum d (ActualWidth b) 2,columnSum d (ActualWidth b) 3]=_
    rw [columnsD 0 (by omega),columnsD 1 (by omega),
      columnsD 2 (by omega),columnsD 3 (by omega),
      headZero,headOne,headTwo,fourth]
  obtain ⟨_same,q,path⟩ := actual_recent_prefix_predecessors
    b (ActualWidth b) 4 7 d (by decide) (by omega) (by omega) canonical
  rw [word] at path
  have choice : 2+9*a=2 ∨ 2+9*a=11 := by omega
  have bound := fourth_fourteen_paths_bound 7 (2+9*a) q choice path
  omega

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion
