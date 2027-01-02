import P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut.ImportedAudit
open DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
set_option autoImplicit false
set_option Elab.async false

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (eOne : carry (ActualColumns (s+1)) (ActualWidth r-4)=1)
    (kOne : carry (ActualColumns (s+2)) (ActualWidth r-4)=1) :
    FreshFourteenSmallFourthPortsData b s r W ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 :=
  zero_fourth_next_reflected_pair b s r W ports zero eOne kOne

#check zero_fourth_next_reflected_pair
#print axioms zero_fourth_next_reflected_pair

example
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0) :
    FreshFourteenSmallFourthPortsData b s r W ∧
      ActualColumns r 3≤17 :=
  zero_fourth_source_fourth_upper b s r W ports zero

#check zero_fourth_source_fourth_upper
#print axioms zero_fourth_source_fourth_upper

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut.ImportedAudit

namespace P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement
set_option autoImplicit false
set_option Elab.async false

example  (b s r W : Nat) :
    FreshFourteenSmallFourthPortsData b s r W = (FreshFourteenFourthRankData b s r W ∧
  (ActualColumns b 3≤4 →
    ActualColumns s 2=10 ∧
      carry (ActualColumns b) (ActualWidth b-3)=0 ∧
      carry (ActualColumns b) 4=0 ∧
      ActualColumns (b+1) 3=ActualColumns b 3+2 ∧
      carry (ActualColumns (b+1)) 4=0 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-3)=0 ∧
      ActualColumns s 3=2*ActualColumns b 3+4+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+1) 2=8 ∧
      ActualColumns r 2=7+2*carry (ActualColumns (s+2)) (ActualWidth r-3)+carry (ActualColumns (s+3)) (ActualWidth r-3) ∧
      (ActualColumns b 3=0 →
      ActualColumns s 3=4+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+1) 3=5+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+2) 3=10+2*carry (ActualColumns (b+1)) (ActualWidth s-4)+carry (ActualColumns (s+1)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+2)) (ActualWidth r-3)=1 ∧
      ActualColumns (s+3) 3=1+4*carry (ActualColumns (b+1)) (ActualWidth s-4)+2*carry (ActualColumns (s+1)) (ActualWidth r-4)+carry (ActualColumns (s+2)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+3)) (ActualWidth r-3)=0 ∧
      ActualColumns r 2=9 ∧
      ActualColumns r 3=3+8*carry (ActualColumns (b+1)) (ActualWidth s-4)+4*carry (ActualColumns (s+1)) (ActualWidth r-4)+2*carry (ActualColumns (s+2)) (ActualWidth r-4)+carry (ActualColumns (s+3)) (ActualWidth r-4)) ∧
      (ActualColumns b 3=1 →
      ActualColumns (b+1) 3=3 ∧
      ActualColumns s 3=6 ∧
      ActualColumns (s+1) 3=7 ∧
      ActualColumns (s+2) 3=14 ∧
      ActualColumns (s+3) 3=9 ∧
      ActualColumns r 3=9 ∧
      ActualColumns r 2=9 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=0 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-3)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-3)=0) ∧
      (ActualColumns b 3=2 →
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
      ActualColumns s 3=9 ∧
      carry (ActualColumns s) (ActualWidth s-3)=carry (ActualColumns s) (ActualWidth s-4) ∧
      ActualColumns (s+1) 3=carry (ActualColumns s) (ActualWidth s-4) ∧
      ActualColumns (s+2) 3=2*carry (ActualColumns s) (ActualWidth s-4)+carry (ActualColumns (s+1)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+2)) (ActualWidth r-3)=0 ∧
      ActualColumns (s+3) 3=1+4*carry (ActualColumns s) (ActualWidth s-4)+2*carry (ActualColumns (s+1)) (ActualWidth r-4)+carry (ActualColumns (s+2)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+3)) (ActualWidth r-3)=0 ∧
      ActualColumns r 2=7 ∧
      ActualColumns r 3=3+8*carry (ActualColumns s) (ActualWidth s-4)+4*carry (ActualColumns (s+1)) (ActualWidth r-4)+2*carry (ActualColumns (s+2)) (ActualWidth r-4)+carry (ActualColumns (s+3)) (ActualWidth r-4)) ∧
      (ActualColumns b 3=3 →
      ActualColumns s 3=10+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+1) 3=2+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+2) 3=4+2*carry (ActualColumns (b+1)) (ActualWidth s-4)+carry (ActualColumns (s+1)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+2)) (ActualWidth r-3)=0 ∧
      ActualColumns (s+3) 3=9+4*carry (ActualColumns (b+1)) (ActualWidth s-4)+2*carry (ActualColumns (s+1)) (ActualWidth r-4)+carry (ActualColumns (s+2)) (ActualWidth r-4) ∧
      ActualColumns r 2=7+carry (ActualColumns (s+3)) (ActualWidth r-3) ∧
      7≤ActualColumns r 2 ∧
      ActualColumns r 2≤8 ∧
      (ActualColumns (s+3) 3=9 →
        carry (ActualColumns (b+1)) (ActualWidth s-4)=0 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-3)=carry (ActualColumns (s+3)) (ActualWidth r-4) ∧
      ActualColumns r 3=9*(1-carry (ActualColumns (s+3)) (ActualWidth r-4)))) ∧
      (ActualColumns b 3=4 →
      ActualColumns s 3=12+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+1) 3=4+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
      ActualColumns (s+2) 3=8+2*carry (ActualColumns (b+1)) (ActualWidth s-4)+carry (ActualColumns (s+1)) (ActualWidth r-4) ∧
      (carry (ActualColumns (b+1)) (ActualWidth s-4)=1 →
        carry (ActualColumns (s+2)) (ActualWidth r-3)=1 ∧
      ActualColumns (s+3) 3=1+2*carry (ActualColumns (s+1)) (ActualWidth r-4)+carry (ActualColumns (s+2)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+3)) (ActualWidth r-3)=0 ∧
      ActualColumns r 2=9 ∧
      ActualColumns r 3=3+4*carry (ActualColumns (s+1)) (ActualWidth r-4)+2*carry (ActualColumns (s+2)) (ActualWidth r-4)+carry (ActualColumns (s+3)) (ActualWidth r-4)) ∧
      (carry (ActualColumns (b+1)) (ActualWidth s-4)=0 → carry (ActualColumns (s+1)) (ActualWidth r-4)=0 →
        carry (ActualColumns (s+2)) (ActualWidth r-3)=0 ∧
      ActualColumns (s+3) 3=17+carry (ActualColumns (s+2)) (ActualWidth r-4) ∧
      carry (ActualColumns (s+3)) (ActualWidth r-3)=1 ∧
      ActualColumns r 2=8 ∧
      ActualColumns r 3=15+2*carry (ActualColumns (s+2)) (ActualWidth r-4)+carry (ActualColumns (s+3)) (ActualWidth r-4)) ∧
      (carry (ActualColumns (b+1)) (ActualWidth s-4)=0 → carry (ActualColumns (s+1)) (ActualWidth r-4)=1 →
        ActualColumns (s+2) 3=9 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-3)=carry (ActualColumns (s+2)) (ActualWidth r-4) ∧
      ActualColumns (s+3) 3=9*(1-carry (ActualColumns (s+2)) (ActualWidth r-4)) ∧
      (carry (ActualColumns (s+2)) (ActualWidth r-4)=0 → carry (ActualColumns (s+3)) (ActualWidth r-3)=carry (ActualColumns (s+3)) (ActualWidth r-4) ∧
      ActualColumns r 2=7+carry (ActualColumns (s+3)) (ActualWidth r-4) ∧
      ActualColumns r 3=9*(1-carry (ActualColumns (s+3)) (ActualWidth r-4))) ∧
      (carry (ActualColumns (s+2)) (ActualWidth r-4)=1 → carry (ActualColumns (s+3)) (ActualWidth r-3)=0 ∧
      ActualColumns r 2=9 ∧
      ActualColumns r 3=1+carry (ActualColumns (s+3)) (ActualWidth r-4)))))) := rfl

#check P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts.FreshFourteenSmallFourthPortsData
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts.FreshFourteenSmallFourthPortsData

end P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts

namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds
set_option autoImplicit false
set_option Elab.async false

example  (b s r W : Nat) :
    FreshFourteenFourthRankData b s r W = (FreshFourteenFourthData b s r W ∧
  ((ActualColumns s 2=11 ∧
      wordPrefix (ActualColumns b) 4=[14,3,2,9] ∧
      DecimalDigits.carry (ActualColumns b) 3=0) ∨
    (ActualColumns s 2=10 ∧
      wordPrefix (ActualColumns b) 4=[14,3,11,ActualColumns b 3] ∧
      ActualColumns b 3≤5 ∧
      DecimalDigits.carry (ActualColumns b) 3=1)) ∧
  ActualColumns b 3≠14) := rfl

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement.FreshFourteenFourthRankData
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement.FreshFourteenFourthRankData

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement

namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
set_option autoImplicit false
set_option Elab.async false

example  (b s r W : Nat) :
    FreshFourteenFourthData b s r W = (FreshFourteenActualColumnsHistory b s r W ∧ EntryHistoryData r ∧
  FreshFourteenFourthCells b s r ∧
  (ActualColumns s 2=10 →
    ActualColumns (b+1) 3≤7 ∧ 2≤ActualColumns s 3 ∧
    (ActualColumns s 3≤6 ∨ (9≤ActualColumns s 3 ∧ ActualColumns s 3≤15)) ∧
    (ActualColumns b 3≤5 ∨ (9≤ActualColumns b 3 ∧ ActualColumns b 3≤14)) ∧
    (ActualColumns b 3=9 → carry (ActualColumns b) 3=1) ∧
    ActualColumns (s+1) 3≤7) ∧
  (ActualColumns s 2=11 →
    9≤ActualColumns (b+1) 3 ∧ ActualColumns (b+1) 3≤12 ∧
    (ActualColumns s 3≤5 ∨ ActualColumns s 3=9) ∧
    ((7≤ActualColumns b 3 ∧ ActualColumns b 3≤9) ∨
      (16≤ActualColumns b 3 ∧ ActualColumns b 3≤18)) ∧
    (ActualColumns b 3=9 → carry (ActualColumns b) 3=0) ∧
    (ActualColumns s 3=9 →
      carry (ActualColumns s) (ActualWidth s-3)=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      ActualColumns (b+1) 3=9 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1) ∧
    2≤ActualColumns (s+1) 3) ∧
  (ActualColumns b 3=14 →
    ActualColumns s 2=10 ∧ ActualColumns (b+1) 3=7 ∧
    ActualColumns s 3=14+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
    ActualColumns (s+1) 3=6+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
    carry (ActualColumns (s+2)) (ActualWidth r-3)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-3)=0 ∧
    ActualColumns r 2=9)) := rfl

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthData
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthData

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
set_option autoImplicit false
set_option Elab.async false

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    3<L := held.room

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.room
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.room

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    q 3≤18 := held.valueBound

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.valueBound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.valueBound

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    carry q 3≤1 := held.ordinaryBound

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.ordinaryBound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.ordinaryBound

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    carry q (L-3)≤1 := held.reflectedBound

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.reflectedBound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.reflectedBound

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    carry q 4≤1 := held.nextOrdinaryBound

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.nextOrdinaryBound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.nextOrdinaryBound

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    carry q (L-4)≤1 := held.nextReflectedBound

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.nextReflectedBound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.nextReflectedBound

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    carry q 4=(q 3+carry q 3)/10 := held.ordinary

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.ordinary
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.ordinary

example  (L : Nat) (q : Nat → Nat) (held : FourthColumnCuts L q) :
    carry q (L-3)=(q 3+carry q (L-4))/10 := held.reflected

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.reflected
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts.reflected

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
set_option autoImplicit false
set_option Elab.async false

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    5≤ActualWidth b := held.sourceRoom

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceRoom
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceRoom

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    6≤ActualWidth s := held.currentRoom

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentRoom
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentRoom

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualWidth b+1=ActualWidth s := held.sourceWidth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceWidth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceWidth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualWidth s+1=ActualWidth r := held.nextWidth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.nextWidth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.nextWidth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualWidth (b+1)=ActualWidth s := held.middleWidth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleWidth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleWidth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualWidth (s+1)=ActualWidth r := held.vWidth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vWidth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vWidth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualWidth (s+2)=ActualWidth r := held.xWidth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xWidth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xWidth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualWidth (s+3)=ActualWidth r := held.yWidth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yWidth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yWidth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    FourthColumnCuts (ActualWidth b) (ActualColumns b) := held.sourceCuts

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceCuts

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    FourthColumnCuts (ActualWidth s) (ActualColumns (b+1)) := held.middleCuts

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleCuts

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    FourthColumnCuts (ActualWidth s) (ActualColumns s) := held.currentCuts

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentCuts

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    FourthColumnCuts (ActualWidth r) (ActualColumns (s+1)) := held.vCuts

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vCuts

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    FourthColumnCuts (ActualWidth r) (ActualColumns (s+2)) := held.xCuts

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xCuts

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    FourthColumnCuts (ActualWidth r) (ActualColumns (s+3)) := held.yCuts

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yCuts
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yCuts

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns b) 2=0 := held.sourceOrdinaryTwo

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceOrdinaryTwo
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceOrdinaryTwo

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns b 2=2+9*carry (ActualColumns b) 3 := held.sourceThird

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceThird
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceThird

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3)+
      carry (ActualColumns b) 3=
    2+carry (ActualColumns b) (ActualWidth b-3) := held.sourceDelay

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceDelay
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceDelay

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns (b+1) 3=
      (ActualColumns b 3+carry (ActualColumns b) 3)%10+
      extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3) := held.sourceFourth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceFourth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.sourceFourth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (b+1)) 3=0 := held.middleOrdinaryThree

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleOrdinaryThree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleOrdinaryThree

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns s 2=10+carry (ActualColumns (b+1)) (ActualWidth s-3) := held.currentThird

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentThird
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentThird

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns s 3=ActualColumns (b+1) 3%10+
      (ActualColumns (b+1) 3+
        carry (ActualColumns (b+1)) (ActualWidth s-4))%10 := held.middleFourth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleFourth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.middleFourth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns s) 3=1 := held.currentOrdinaryThree

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentOrdinaryThree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentOrdinaryThree

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns s) (ActualWidth s-2)=1 := held.currentReflectedTwo

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentReflectedTwo
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentReflectedTwo

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    extended (ActualColumns s) (ActualWidth s) (ActualWidth s-3)=
      carry (ActualColumns (b+1)) (ActualWidth s-3)+
      carry (ActualColumns s) (ActualWidth s-3) := held.currentDelay

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentDelay
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentDelay

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns (s+1) 3=(ActualColumns s 3+1)%10+
      carry (ActualColumns (b+1)) (ActualWidth s-3)+
      carry (ActualColumns s) (ActualWidth s-3) := held.currentFourth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentFourth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.currentFourth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns (s+1) 2=8+
      carry (ActualColumns (b+1)) (ActualWidth s-3) := held.vThird

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vThird
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vThird

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (s+1)) 3=0 := held.vOrdinaryThree

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vOrdinaryThree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vOrdinaryThree

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (s+1)) (ActualWidth r-3)=0 := held.vReflectedThree

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vReflectedThree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vReflectedThree

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns (s+2) 3=2*ActualColumns (s+1) 3+
      carry (ActualColumns (s+1)) (ActualWidth r-4) := held.vFourth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vFourth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.vFourth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (s+2)) 3=1 := held.xOrdinaryThree

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xOrdinaryThree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xOrdinaryThree

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns (s+3) 3=(ActualColumns (s+2) 3+1)%10+
      (ActualColumns (s+2) 3+
        carry (ActualColumns (s+2)) (ActualWidth r-4))%10 := held.xFourth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xFourth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.xFourth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (s+3)) 3=1 := held.yOrdinaryThree

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yOrdinaryThree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yOrdinaryThree

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    ActualColumns r 3=(ActualColumns (s+3) 3+1)%10+
      (ActualColumns (s+3) 3+
        carry (ActualColumns (s+3)) (ActualWidth r-4))%10 := held.yFourth

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yFourth
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.yFourth

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (b+1)) (ActualWidth s-3)≤
      carry (ActualColumns (s+2)) (ActualWidth r-3)+
      carry (ActualColumns (s+3)) (ActualWidth r-3) := held.selectorLower

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.selectorLower
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.selectorLower

example  (b s r : Nat) (held : FreshFourteenFourthCells b s r) :
    carry (ActualColumns (s+2)) (ActualWidth r-3)+
      carry (ActualColumns (s+3)) (ActualWidth r-3)≤
    carry (ActualColumns (b+1)) (ActualWidth s-3)+1 := held.selectorUpper

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.selectorUpper
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells.selectorUpper

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

namespace P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
set_option autoImplicit false
set_option Elab.async false

example  (b s r W : Nat) :
    FreshFourteenActualColumnsHistory b s r W = (FreshFourteenOrigin b s ∧ TenEntrySecond s r ∧
  TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
    (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
    (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
  OuterTenEntry s ∧
  ∃ d e f : Nat → Nat,
    FreshFourteenRestriction b (ActualWidth b) (ActualWidth (b+1))
      (ActualWidth s) (ActualColumns s 1) (ActualColumns s 2) d e f ∧
    (∀ i,i<ActualWidth b →
      columnSum d (ActualWidth b) i=ActualColumns b i) ∧
    (∀ i,i<ActualWidth (b+1) →
      columnSum e (ActualWidth (b+1)) i=ActualColumns (b+1) i) ∧
    (∀ i,i<ActualWidth s →
      columnSum f (ActualWidth s) i=ActualColumns s i) ∧
    ActualWidth b+1=ActualWidth (b+1) ∧
    ActualWidth (b+1)=ActualWidth s ∧
    5≤ActualWidth b ∧ 6≤ActualWidth s ∧
    ActualColumns s 1=16 ∧
    (ActualColumns s 2=10 ∨ ActualColumns s 2=11) ∧
    Direct196Nongrowth.FirstHitIncomingElevenTemporal.ActualHigh s=1 ∧
    DecimalDigits.carry (ActualColumns s) 2=1 ∧
    ∃ a n z, a<2 ∧ n<2 ∧ z<2 ∧
      wordPrefix (ActualColumns b) 3=[14,3,2+9*a] ∧
      wordPrefix (ActualColumns (b+1)) 3=[5,8,5] ∧
      wordPrefix (ActualColumns s) 3=[10,16,10+z] ∧
      NoOverflow [10,16,ActualColumns s 2] [5,8,5] 0 0 ∧
      OverflowTail [8,5] [3,2+9*a] 14 1 1 ∧
      SevenColumn.carry 3 a=0 ∧
      SevenColumn.carry (2+9*a) n=a ∧
      SevenColumn.carry (2+9*a) 0=a ∧
      ActualColumns s 2=10+z ∧ SevenColumn.carry 5 z=0) := rfl

#check P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenActualColumnsHistory
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenActualColumnsHistory

end P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter

namespace P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
set_option autoImplicit false
set_option Elab.async false

example  (b s : Nat) :
    FreshFourteenOrigin b s = (s=b+2 ∧ ActualHead b=14 ∧ ActualHead (b+1)=5 ∧
  ActualGrowth b=1 ∧ ActualGrowth (b+1)=0 ∧
  ActualWidth s=ActualWidth b+1) := rfl

#check P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenOrigin
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenOrigin

end P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter

namespace Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
set_option autoImplicit false
set_option Elab.async false

example  (r : Nat) :
    EntryHistoryData r = (OuterElevenEntry r ∧
  (∀ u,u≤r → Admissible (ActualWidth u) (ActualColumns u)) ∧
  (∀ u,u<r →
    ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
    ∀ j,j<ActualWidth (u+1) →
      ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j) ∧
  r+8≤4*ActualWidth r ∧
  ((∃ s,FourteenEntrySecond s r) ∨ (∃ s,TenEntrySecond s r))) := rfl

#check Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.EntryHistoryData
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.EntryHistoryData

end Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

namespace Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
set_option autoImplicit false
set_option Elab.async false

example  (s r : Nat) :
    TenEntrySecond s r = ((r=s+4 ∧ ActualHead s=10 ∧ ActualHead (s+1)=1 ∧
    ActualHead (s+2)=2 ∧ ActualHead (s+3)=5 ∧ ActualHead r=11 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
    ActualGrowth (s+2)=0 ∧ ActualGrowth (s+3)=0 ∧
    ActualHigh (s+1)=0 ∧ ActualHigh (s+2)=1 ∧ ActualHigh (s+3)=1 ∧
    ActualWidth r=ActualWidth s+1) ∧
  ActualColumns (s+1) 1=8 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=0 ∧
  ActualColumns (s+2) 1=16 ∧
  carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-1)=1 ∧
  ActualColumns (s+3) 1=13 ∧
  carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-1)=1 ∧
  ((ActualColumns s 1=7 ∧ ActualHigh s=0 ∧ carry (ActualColumns s) 2=0) ∨
    (ActualColumns s 1=16 ∧ ActualHigh s=1 ∧ carry (ActualColumns s) 2=1))) := rfl

#check Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.TenEntrySecond
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.TenEntrySecond

end Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example  (t : Nat) :
    ActualWidth t = ((iterPairs (columnSum SeedDigits 3) 3 t).1) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualWidth
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualWidth

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example  (t i : Nat) :
    ActualColumns t i = ((iterPairs (columnSum SeedDigits 3) 3 t).2 i) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualColumns
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualColumns

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example  (t : Nat) :
    ActualHead t = (ActualColumns t 0) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualHead
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualHead

end P196.Research.Actual196OuterTenTemporalEntry

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example  (t : Nat) :
    ActualGrowth t = (carry (ActualColumns t) (ActualWidth t)) := rfl

#check P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth
#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth

end P196.Research.Actual196OuterTenTemporalEntry

namespace FoldedDecimal
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example  (L : Nat) (q : Nat → Nat) :
    Admissible L q = (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := rfl

#check FoldedDecimal.Admissible
#print axioms FoldedDecimal.Admissible

end FoldedDecimal

namespace DecimalDigits
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  DecimalDigits.carry_bounded q L hq

#check DecimalDigits.carry_bounded
#print axioms DecimalDigits.carry_bounded

end DecimalDigits

namespace FoldedDecimal
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  FoldedDecimal.folded_carry_transition q L i hi hs

#check FoldedDecimal.folded_carry_transition
#print axioms FoldedDecimal.folded_carry_transition

end FoldedDecimal

namespace FoldedDecimal
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#check FoldedDecimal.folded_emission_no_overflow
#print axioms FoldedDecimal.folded_emission_no_overflow

end FoldedDecimal

namespace FoldedDecimal
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) :
    nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) :=
  FoldedDecimal.folded_emission_overflow q L i hi hc

#check FoldedDecimal.folded_emission_overflow
#print axioms FoldedDecimal.folded_emission_overflow

end FoldedDecimal

namespace FoldedDecimal
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 :=
  FoldedDecimal.folded_delay_update q L i hi hs

#check FoldedDecimal.folded_delay_update
#print axioms FoldedDecimal.folded_delay_update

end FoldedDecimal

