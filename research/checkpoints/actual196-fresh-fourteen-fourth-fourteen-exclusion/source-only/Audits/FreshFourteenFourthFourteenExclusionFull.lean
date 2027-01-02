import P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth
import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound
import P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion

-- SOURCE_ONLY_UNCOMPILED; exact direct-interface audit, not an execution report.
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

macro "fresh14FourthPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩
macro "fresh14EarlierPrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

namespace Fresh14EarlierFullDirectAudit

section Contract_0
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open P196.Research.Actual196OuterTenReturnThirdColumns
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory

example (N K W : Nat) (U V X Y S P : Nat → Nat) : Prop :=
  @Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory.TenTwoExitColumnsAt N K W U V X Y S P

example (N K W : Nat) (U V X Y S P : Nat → Nat) :
    Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory.TenTwoExitColumnsAt N K W U V X Y S P ↔
    (4<N ∧ N+1=K ∧ K+1=W ∧
  ((U 1=7 ∧ carry U 2=0) ∨ (U 1=16 ∧ carry U 2=1)) ∧
  (V 2=8 ∨ V 2=9) ∧
  U 2+7=V 2+9*carry U (N-2) ∧
  carry U 3=carry U (N-2) ∧
  extended U N (N-3)+carry U 3+7=V 2+carry U (N-3) ∧
  carry U (N-2)≤1 ∧ carry U (N-3)≤1 ∧
  (U 2=1 ∨ U 2=2 ∨ U 2=10 ∨ U 2=11) ∧
  carry V 3=0 ∧ carry V (K-3)=0 ∧
  carry X 3=1 ∧ carry Y 3=1 ∧
  X 2=2*(V 2) ∧
  Y 2+19=4*(V 2)+carry X (K-3) ∧
  S 2+19=2*(Y 2)+carry Y (K-3) ∧
  P 2+10*carry S 3=S 2+7+carry S (K-2) ∧
  carry S 3=S 2/10 ∧
  carry S (K-2)=(S 2+carry S (K-3))/10 ∧
  14≤P 2 ∧ P 2≤17 ∧
  (S 2=7 ∨ S 2=8 ∨ S 2=9 ∨ S 2=16 ∨ S 2=17 ∨ S 2=18)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory.TenTwoExitColumnsAt
end Contract_0

section Contract_1
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

example (r : Nat) : Prop :=
  @Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.EntryHistoryData r

example (r : Nat) :
    Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.EntryHistoryData r ↔
    (OuterElevenEntry r ∧
  (∀ u,u≤r → Admissible (ActualWidth u) (ActualColumns u)) ∧
  (∀ u,u<r →
    ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
    ∀ j,j<ActualWidth (u+1) →
      ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j) ∧
  r+8≤4*ActualWidth r ∧
  ((∃ s,FourteenEntrySecond s r) ∨ (∃ s,TenEntrySecond s r))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.EntryHistoryData
end Contract_1

section Contract_2
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

example (s r : Nat) : Prop :=
  @Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.TenEntrySecond s r

example (s r : Nat) :
    Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.TenEntrySecond s r ↔
    ((r=s+4 ∧ ActualHead s=10 ∧ ActualHead (s+1)=1 ∧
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
    (ActualColumns s 1=16 ∧ ActualHigh s=1 ∧ carry (ActualColumns s) 2=1))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory.TenEntrySecond
end Contract_2

section Contract_3
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry

example (t i : Nat) : Nat :=
  @P196.Research.Actual196OuterTenTemporalEntry.ActualColumns t i

example (t i : Nat) :
    P196.Research.Actual196OuterTenTemporalEntry.ActualColumns t i =
    ((iterPairs (columnSum SeedDigits 3) 3 t).2 i) := by
  exact rfl

#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualColumns
end Contract_3

section Contract_4
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry

example (t : Nat) : Nat :=
  @P196.Research.Actual196OuterTenTemporalEntry.ActualWidth t

example (t : Nat) :
    P196.Research.Actual196OuterTenTemporalEntry.ActualWidth t =
    ((iterPairs (columnSum SeedDigits 3) 3 t).1) := by
  exact rfl

#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualWidth
end Contract_4

section Contract_5
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry

example (t : Nat) : Nat :=
  @P196.Research.Actual196OuterTenTemporalEntry.ActualHead t

example (t : Nat) :
    P196.Research.Actual196OuterTenTemporalEntry.ActualHead t =
    (ActualColumns t 0) := by
  exact rfl

#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualHead
end Contract_5

section Contract_6
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry

example (t : Nat) : Nat :=
  @P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth t

example (t : Nat) :
    P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth t =
    (carry (ActualColumns t) (ActualWidth t)) := by
  exact rfl

#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualGrowth
end Contract_6

section Contract_7
open DecimalDigits
open FoldedDecimal

example (L : Nat) (q : Nat → Nat) : Prop :=
  @FoldedDecimal.Admissible L q

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by
  exact Iff.rfl

#print axioms FoldedDecimal.Admissible
end Contract_7

section Contract_8
open DecimalDigits
open FoldedDecimal

example (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=
  @FoldedDecimal.nextColumns q L i

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := by
  exact rfl

#print axioms FoldedDecimal.nextColumns
end Contract_8

section Contract_9
open DecimalDigits
open FoldedDecimal

example (q : Nat → Nat) (L : Nat) : Nat :=
  @FoldedDecimal.nextWidth q L

example (q : Nat → Nat) (L : Nat) :
    FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := by
  exact rfl

#print axioms FoldedDecimal.nextWidth
end Contract_9

section Contract_10
open DecimalDigits

example (q : Nat → Nat) : Nat → Nat :=
  @DecimalDigits.carry q

example (q : Nat → Nat) :
    DecimalDigits.carry q 0=0 ∧
    ∀ i, DecimalDigits.carry q (i+1)=(q i+DecimalDigits.carry q i)/10 := by
  exact ⟨rfl,fun _ => rfl⟩

#print axioms DecimalDigits.carry
end Contract_10

section Contract_11
open DecimalDigits

example (q : Nat → Nat) (L i : Nat) : Nat :=
  @DecimalDigits.extended q L i

example (q : Nat → Nat) (L i : Nat) :
    DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := by
  exact rfl

#print axioms DecimalDigits.extended
end Contract_11

section Contract_12
open DecimalDigits

example (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=
  @DecimalDigits.columnSum d L i

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := by
  exact rfl

#print axioms DecimalDigits.columnSum
end Contract_12

section Contract_13
open DecimalDigits

example (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=
  @DecimalDigits.reflected d L i

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := by
  exact rfl

#print axioms DecimalDigits.reflected
end Contract_13

section Contract_14
open DecimalDigits

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact @DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded
end Contract_14

section Contract_15
open DecimalDigits
open FoldedDecimal

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact @FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition
end Contract_15

section Contract_16
open DecimalDigits
open FoldedDecimal

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 := by
  exact @FoldedDecimal.folded_delay_update q L i hi hs

#print axioms FoldedDecimal.folded_delay_update
end Contract_16

section Contract_17
open DecimalDigits
open FoldedDecimal

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1) : nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) := by
  exact @FoldedDecimal.folded_emission_overflow q L i hi hc

#print axioms FoldedDecimal.folded_emission_overflow
end Contract_17

section Contract_18
open DecimalDigits
open FoldedDecimal

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) : nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := by
  exact @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.folded_emission_no_overflow
end Contract_18

section Contract_19
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter

example (b s : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenOrigin b s

example (b s : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenOrigin b s ↔
    (s=b+2 ∧ ActualHead b=14 ∧ ActualHead (b+1)=5 ∧
  ActualGrowth b=1 ∧ ActualGrowth (b+1)=0 ∧
  ActualWidth s=ActualWidth b+1) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenOrigin
end Contract_19

section Contract_20
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter

example (b s r W : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenActualColumnsHistory b s r W

example (b s r W : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenActualColumnsHistory b s r W ↔
    (FreshFourteenOrigin b s ∧ TenEntrySecond s r ∧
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
      ActualColumns s 2=10+z ∧ SevenColumn.carry 5 z=0) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter.FreshFourteenActualColumnsHistory
end Contract_20

section Contract_21
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction

example (t K J L x y : Nat) (d e f : Nat → Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.GrowingFlatTenHistory t K J L x y d e f

example (t K J L x y : Nat) (d e f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.GrowingFlatTenHistory t K J L x y d e f ↔
    (Canonical (orbit 196 t) d K ∧
  Canonical (orbit 196 (t+1)) e J ∧
  Canonical (orbit 196 (t+2)) f L ∧
  PreviousColumnRow (t+1) J e d K 1 ∧
  PreviousColumnRow (t+2) L f e J 0 ∧
  5≤L ∧ wordPrefix (columnSum f L) 3=[10,x,y] ∧
  (x=7 ∨ x=16) ∧ (y=1 ∨ y=2 ∨ y=10 ∨ y=11)) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.GrowingFlatTenHistory
end Contract_21

section Contract_22
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
open P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction

example (t K J L x y : Nat) (d e f : Nat → Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.FreshFourteenRestriction t K J L x y d e f

example (t K J L x y : Nat) (d e f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.FreshFourteenRestriction t K J L x y d e f ↔
    (GrowingFlatTenHistory t K J L x y d e f ∧
  K+1=J ∧ J=L ∧ 5≤K ∧ 6≤L ∧ x=16 ∧ (y=10 ∨ y=11) ∧
  ∃ r n z, r<2 ∧ n<2 ∧ z<2 ∧
    wordPrefix (columnSum d K) 3=[14,3,2+9*r] ∧
    wordPrefix (columnSum e J) 3=[5,8,5] ∧
    NoOverflow [10,16,y] [5,8,5] 0 0 ∧
    OverflowTail [8,5] [3,2+9*r] 14 1 1 ∧
    SevenColumn.carry 3 r=0 ∧
    SevenColumn.carry (2+9*r) n=r ∧
    SevenColumn.carry (2+9*r) 0=r ∧
    y=10+z ∧ SevenColumn.carry 5 z=0) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction.FreshFourteenRestriction
end Contract_22

section Contract_23
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection

example (q : Nat → Nat) (k : Nat) : List Nat :=
  @SevenColumnProjection.wordPrefix q k

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k =
    (segment q 0 k) := by
  exact rfl

#print axioms SevenColumnProjection.wordPrefix
end Contract_23

section Contract_24
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection

example (q : Nat → Nat) (start : Nat) : Nat → List Nat :=
  @SevenColumnProjection.segment q start

example (q : Nat → Nat) (start : Nat) :
    SevenColumnProjection.segment q start 0=[] ∧
    ∀ n, SevenColumnProjection.segment q start (n+1)=
      q start :: SevenColumnProjection.segment q (start+1) n := by
  exact ⟨rfl,fun _ => rfl⟩

#print axioms SevenColumnProjection.segment
end Contract_24

section Contract_25
open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (q : Nat → Nat) (i : Nat) : Nat :=
  @DecimalDigits.output q i

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.output q i =
    ((q i + carry q i) % 10) := by
  exact rfl

#print axioms DecimalDigits.output
end Contract_25

section Contract_26
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

example (L : Nat) (q : Nat → Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts L q

example (L : Nat) (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts L q ↔
    ((3<L) ∧
    (q 3≤18) ∧
    (carry q 3≤1) ∧
    (carry q (L-3)≤1) ∧
    (carry q 4≤1) ∧
    (carry q (L-4)≤1) ∧
    (carry q 4=(q 3+carry q 3)/10) ∧
    (carry q (L-3)=(q 3+carry q (L-4))/10)) := by
  constructor
  · intro h
    exact ⟨h.room,h.valueBound,h.ordinaryBound,h.reflectedBound,h.nextOrdinaryBound,h.nextReflectedBound,h.ordinary,h.reflected⟩
  · intro h
    rcases h with ⟨f0,f1,f2,f3,f4,f5,f6,f7⟩
    exact ⟨f0,f1,f2,f3,f4,f5,f6,f7⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FourthColumnCuts
end Contract_26

section Contract_27
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

theorem PrivateFourthHelperSignature_Parent (L : Nat) (q : Nat → Nat) (admissible : Admissible L q)
    (room : 3<L) : FourthColumnCuts L q := by
  exact fresh14FourthPrivate[fourth_column_cuts] L q admissible room

#print axioms PrivateFourthHelperSignature_Parent
end Contract_27

section Contract_28
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

example (b s r : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells b s r

example (b s r : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells b s r ↔
    ((5≤ActualWidth b) ∧
    (6≤ActualWidth s) ∧
    (ActualWidth b+1=ActualWidth s) ∧
    (ActualWidth s+1=ActualWidth r) ∧
    (ActualWidth (b+1)=ActualWidth s) ∧
    (ActualWidth (s+1)=ActualWidth r) ∧
    (ActualWidth (s+2)=ActualWidth r) ∧
    (ActualWidth (s+3)=ActualWidth r) ∧
    (FourthColumnCuts (ActualWidth b) (ActualColumns b)) ∧
    (FourthColumnCuts (ActualWidth s) (ActualColumns (b+1))) ∧
    (FourthColumnCuts (ActualWidth s) (ActualColumns s)) ∧
    (FourthColumnCuts (ActualWidth r) (ActualColumns (s+1))) ∧
    (FourthColumnCuts (ActualWidth r) (ActualColumns (s+2))) ∧
    (FourthColumnCuts (ActualWidth r) (ActualColumns (s+3))) ∧
    (carry (ActualColumns b) 2=0) ∧
    (ActualColumns b 2=2+9*carry (ActualColumns b) 3) ∧
    (extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3)+
      carry (ActualColumns b) 3=
    2+carry (ActualColumns b) (ActualWidth b-3)) ∧
    (ActualColumns (b+1) 3=
      (ActualColumns b 3+carry (ActualColumns b) 3)%10+
      extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3)) ∧
    (carry (ActualColumns (b+1)) 3=0) ∧
    (ActualColumns s 2=10+carry (ActualColumns (b+1)) (ActualWidth s-3)) ∧
    (ActualColumns s 3=ActualColumns (b+1) 3%10+
      (ActualColumns (b+1) 3+
        carry (ActualColumns (b+1)) (ActualWidth s-4))%10) ∧
    (carry (ActualColumns s) 3=1) ∧
    (carry (ActualColumns s) (ActualWidth s-2)=1) ∧
    (extended (ActualColumns s) (ActualWidth s) (ActualWidth s-3)=
      carry (ActualColumns (b+1)) (ActualWidth s-3)+
      carry (ActualColumns s) (ActualWidth s-3)) ∧
    (ActualColumns (s+1) 3=(ActualColumns s 3+1)%10+
      carry (ActualColumns (b+1)) (ActualWidth s-3)+
      carry (ActualColumns s) (ActualWidth s-3)) ∧
    (ActualColumns (s+1) 2=8+
      carry (ActualColumns (b+1)) (ActualWidth s-3)) ∧
    (carry (ActualColumns (s+1)) 3=0) ∧
    (carry (ActualColumns (s+1)) (ActualWidth r-3)=0) ∧
    (ActualColumns (s+2) 3=2*ActualColumns (s+1) 3+
      carry (ActualColumns (s+1)) (ActualWidth r-4)) ∧
    (carry (ActualColumns (s+2)) 3=1) ∧
    (ActualColumns (s+3) 3=(ActualColumns (s+2) 3+1)%10+
      (ActualColumns (s+2) 3+
        carry (ActualColumns (s+2)) (ActualWidth r-4))%10) ∧
    (carry (ActualColumns (s+3)) 3=1) ∧
    (ActualColumns r 3=(ActualColumns (s+3) 3+1)%10+
      (ActualColumns (s+3) 3+
        carry (ActualColumns (s+3)) (ActualWidth r-4))%10) ∧
    (carry (ActualColumns (b+1)) (ActualWidth s-3)≤
      carry (ActualColumns (s+2)) (ActualWidth r-3)+
      carry (ActualColumns (s+3)) (ActualWidth r-3)) ∧
    (carry (ActualColumns (s+2)) (ActualWidth r-3)+
      carry (ActualColumns (s+3)) (ActualWidth r-3)≤
    carry (ActualColumns (b+1)) (ActualWidth s-3)+1)) := by
  constructor
  · intro h
    exact ⟨h.sourceRoom,h.currentRoom,h.sourceWidth,h.nextWidth,h.middleWidth,h.vWidth,h.xWidth,h.yWidth,h.sourceCuts,h.middleCuts,h.currentCuts,h.vCuts,h.xCuts,h.yCuts,h.sourceOrdinaryTwo,h.sourceThird,h.sourceDelay,h.sourceFourth,h.middleOrdinaryThree,h.currentThird,h.middleFourth,h.currentOrdinaryThree,h.currentReflectedTwo,h.currentDelay,h.currentFourth,h.vThird,h.vOrdinaryThree,h.vReflectedThree,h.vFourth,h.xOrdinaryThree,h.xFourth,h.yOrdinaryThree,h.yFourth,h.selectorLower,h.selectorUpper⟩
  · intro h
    rcases h with ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28,f29,f30,f31,f32,f33,f34⟩
    exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27,f28,f29,f30,f31,f32,f33,f34⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthCells
end Contract_28

section Contract_29
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

example (b s r W : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthData b s r W

example (b s r W : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthData b s r W ↔
    (FreshFourteenActualColumnsHistory b s r W ∧ EntryHistoryData r ∧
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
    ActualColumns r 2=9)) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.FreshFourteenFourthData
end Contract_29

section Contract_30
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

example (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) : FreshFourteenFourthData b s r W := by
  exact @P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.supplied_fresh_fourteen_fourth b s r W supplied history

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn.supplied_fresh_fourteen_fourth
end Contract_30

section Contract_31
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry

example  : Nat → Nat :=
  @P196.Research.Actual196OuterTenTemporalEntry.SeedDigits

example  :
    P196.Research.Actual196OuterTenTemporalEntry.SeedDigits =
    (fun i => ([6,9,1] : List Nat).getD i 0) := by
  exact rfl

#print axioms P196.Research.Actual196OuterTenTemporalEntry.SeedDigits
end Contract_31

section Contract_32
open DecimalDigits FoldedDecimal Lychrel196
open OverflowCarryNormalization

example (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat) :=
  @OverflowCarryNormalization.iterPairs q L

example (q : Nat → Nat) (L : Nat) :
    OverflowCarryNormalization.iterPairs q L 0=(L,q) ∧
    ∀ k, OverflowCarryNormalization.iterPairs q L (k+1)=
      (let prev := OverflowCarryNormalization.iterPairs q L k;
       (FoldedDecimal.nextWidth prev.2 prev.1, FoldedDecimal.nextColumns prev.2 prev.1)) := by
  exact ⟨rfl,fun _ => rfl⟩

#print axioms OverflowCarryNormalization.iterPairs
end Contract_32

section Contract_33
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn

theorem PrivateFourthHelperSignature_Current (L : Nat) (q : Nat → Nat) (admissible : Admissible L q)
    (room : 3<L) : FourthColumnCuts L q := by
  exact fresh14EarlierPrivate[fourth_column_cuts] L q admissible room

#print axioms PrivateFourthHelperSignature_Current
end Contract_33

section Contract_34
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn

example (b : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.FreshFourteenPreviousFourthAt b

example (b : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.FreshFourteenPreviousFourthAt b ↔
    ((0<b) ∧
    (b-1+1=b) ∧
    (ActualWidth (b-1)=ActualWidth b) ∧
    (5≤ActualWidth b) ∧
    (Admissible (ActualWidth b) (ActualColumns (b-1))) ∧
    (ActualGrowth (b-1)=0) ∧
    (carry (ActualColumns (b-1)) (ActualWidth b)=0) ∧
    (∀ j,j<ActualWidth b →
    nextColumns (ActualColumns (b-1)) (ActualWidth b) j=ActualColumns b j) ∧
    (wordPrefix (ActualColumns (b-1)) 3=
    [7,1,11+4*carry (ActualColumns b) 3]) ∧
    (carry (ActualColumns (b-1)) 1=0) ∧
    (carry (ActualColumns (b-1)) 2=0) ∧
    (carry (ActualColumns (b-1)) 3=1) ∧
    (carry (ActualColumns (b-1)) (ActualWidth b-1)=0) ∧
    (carry (ActualColumns (b-1)) (ActualWidth b-2)=1) ∧
    (carry (ActualColumns (b-1)) (ActualWidth b-3)=carry (ActualColumns b) 3) ∧
    (FourthColumnCuts (ActualWidth b) (ActualColumns (b-1))) ∧
    (ActualColumns b 3=(ActualColumns (b-1) 3+1)%10+
      (ActualColumns (b-1) 3+
        carry (ActualColumns (b-1)) (ActualWidth b-4))%10)) := by
  constructor
  · intro h
    exact ⟨h.positive,h.clock,h.width,h.room,h.admissible,h.growth,h.flat,h.map,h.prefix,h.ordinaryOne,h.ordinaryTwo,h.ordinaryThree,h.reflectedOne,h.reflectedTwo,h.reflectedThree,h.fourthCuts,h.fourth⟩
  · intro h
    rcases h with ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16⟩
    exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.FreshFourteenPreviousFourthAt
end Contract_34

section Contract_35
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn

example (b s r W : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.FreshFourteenEarlierFourthData b s r W

example (b s r W : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.FreshFourteenEarlierFourthData b s r W ↔
    (FreshFourteenFourthData b s r W ∧ FreshFourteenPreviousFourthAt b ∧
  (ActualColumns b 2=2 →
    wordPrefix (ActualColumns (b-1)) 3=[7,1,11] ∧
    carry (ActualColumns (b-1)) (ActualWidth b-3)=0 ∧
    ActualColumns (b-1) 3+
      carry (ActualColumns (b-1)) (ActualWidth b-4)≤9 ∧
    ActualColumns (b-1) 3≠14 ∧
    ((ActualColumns (b-1) 3≤8 ∧
      ActualColumns b 3=2*ActualColumns (b-1) 3+1+
        carry (ActualColumns (b-1)) (ActualWidth b-4) ∧
      carry (ActualColumns (b-1)) 4=0) ∨
     (ActualColumns (b-1) 3=9 ∧
      carry (ActualColumns (b-1)) (ActualWidth b-4)=0 ∧
      ActualColumns b 3=9 ∧ carry (ActualColumns (b-1)) 4=1))) ∧
  (ActualColumns b 2=11 →
    wordPrefix (ActualColumns (b-1)) 3=[7,1,15] ∧
    carry (ActualColumns (b-1)) (ActualWidth b-3)=1 ∧
    9≤ActualColumns (b-1) 3 ∧
    ((ActualColumns (b-1) 3=9 ∧
      carry (ActualColumns (b-1)) (ActualWidth b-4)=1 ∧
      ActualColumns b 3=0 ∧ carry (ActualColumns (b-1)) 4=1) ∨
     (10≤ActualColumns (b-1) 3 ∧ ActualColumns (b-1) 3≤18 ∧
      ActualColumns b 3+19=2*ActualColumns (b-1) 3+
        carry (ActualColumns (b-1)) (ActualWidth b-4) ∧
      carry (ActualColumns (b-1)) 4=1)))) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.FreshFourteenEarlierFourthData
end Contract_35

section Contract_36
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn

example (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) : FreshFourteenEarlierFourthData b s r W := by
  exact @P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.supplied_fresh_fourteen_earlier_fourth b s r W supplied history

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn.supplied_fresh_fourteen_earlier_fourth
end Contract_36

end Fresh14EarlierFullDirectAudit

namespace Fresh14SecondPreviousFullDelta

section Contract_0
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth

example (b : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.FreshFourteenSecondPreviousAt b

example (b : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.FreshFourteenSecondPreviousAt b ↔
    ((2≤b) ∧
    (b-2+1=b-1) ∧
    (ActualWidth (b-2)=ActualWidth b) ∧
    (5≤ActualWidth b) ∧
    (Admissible (ActualWidth b) (ActualColumns (b-2))) ∧
    (ActualGrowth (b-2)=0) ∧
    (carry (ActualColumns (b-2)) (ActualWidth b)=0) ∧
    (∀ j,j<ActualWidth b →
    nextColumns (ActualColumns (b-2)) (ActualWidth b) j=ActualColumns (b-1) j) ∧
    (wordPrefix (ActualColumns (b-2)) 3=
    [3,10,15+2*carry (ActualColumns b) 3]) ∧
    (carry (ActualColumns (b-2)) 1=0) ∧
    (carry (ActualColumns (b-2)) 2=1) ∧
    (carry (ActualColumns (b-2)) 3=1) ∧
    (carry (ActualColumns (b-2)) (ActualWidth b-1)=1) ∧
    (carry (ActualColumns (b-2)) (ActualWidth b-2)=1) ∧
    (carry (ActualColumns (b-2)) (ActualWidth b-3)=0) ∧
    (FourthColumnCuts (ActualWidth b) (ActualColumns (b-2))) ∧
    (ActualColumns (b-1) 3=(ActualColumns (b-2) 3+1)%10+
      (ActualColumns (b-2) 3+
        carry (ActualColumns (b-2)) (ActualWidth b-4))%10)) := by
  constructor
  · intro h
    exact ⟨h.age,h.clock,h.width,h.room,h.admissible,h.growth,h.flat,h.map,h.prefix,h.ordinaryOne,h.ordinaryTwo,h.ordinaryThree,h.reflectedOne,h.reflectedTwo,h.reflectedThree,h.fourthCuts,h.fourth⟩
  · intro h
    rcases h with ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16⟩
    exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.FreshFourteenSecondPreviousAt
end Contract_0

section Contract_1
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth

example (b s r W : Nat) : Prop :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.FreshFourteenSecondPreviousData b s r W

example (b s r W : Nat) :
    P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.FreshFourteenSecondPreviousData b s r W ↔
    (FreshFourteenEarlierFourthData b s r W ∧
  FreshFourteenSecondPreviousAt b ∧
  ActualColumns (b-2) 3+
    carry (ActualColumns (b-2)) (ActualWidth b-4)≤9 ∧
  ((ActualColumns (b-2) 3≤8 ∧
      ActualColumns (b-1) 3=2*ActualColumns (b-2) 3+1+
        carry (ActualColumns (b-2)) (ActualWidth b-4) ∧
      carry (ActualColumns (b-2)) 4=0) ∨
    (ActualColumns (b-2) 3=9 ∧
      carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
      ActualColumns (b-1) 3=9 ∧
      carry (ActualColumns (b-2)) 4=1)) ∧
  (ActualColumns b 2=2 →
    wordPrefix (ActualColumns (b-2)) 3=[3,10,15] ∧
    ((ActualColumns (b-2) 3≤4 ∧
       2*ActualColumns (b-2) 3+
         carry (ActualColumns (b-2)) (ActualWidth b-4)+
         carry (ActualColumns (b-1)) (ActualWidth b-4)≤8) ∨
     (ActualColumns (b-2) 3=9 ∧
       carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
       carry (ActualColumns (b-1)) (ActualWidth b-4)=0 ∧
       ActualColumns b 3=9 ∧ ActualColumns s 2=11))) ∧
  (ActualColumns b 2=11 →
    wordPrefix (ActualColumns (b-2)) 3=[3,10,17] ∧
    ((4≤ActualColumns (b-2) 3 ∧ ActualColumns (b-2) 3≤8 ∧
       8≤2*ActualColumns (b-2) 3+
         carry (ActualColumns (b-2)) (ActualWidth b-4)+
         carry (ActualColumns (b-1)) (ActualWidth b-4)) ∨
     (ActualColumns (b-2) 3=9 ∧
       carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
       carry (ActualColumns (b-1)) (ActualWidth b-4)=1 ∧
       ActualColumns b 3=0 ∧ ActualColumns s 2=10)))) := by
  exact Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.FreshFourteenSecondPreviousData
end Contract_1

section Contract_2
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth

example (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) : FreshFourteenSecondPreviousData b s r W := by
  exact @P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.supplied_fresh_fourteen_second_previous b s r W supplied history

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth.supplied_fresh_fourteen_second_previous
end Contract_2

end Fresh14SecondPreviousFullDelta

/-! Complete imported applications; no copied candidate proof. -/
set_option autoImplicit false
set_option Elab.async false

namespace FreshFourteenNineColumnActualAncestryAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization LychrelCertificates DecimalQuantitativeMass
open SevenColumnProjection SevenColumn SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry

example
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 9) 15 (wordPrefix (columnSum d L) 9) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors t L d late canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_nine_column_fifteen_predecessors

example
    (t L a b c d e : Nat) (digits : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) digits L)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (word : wordPrefix (columnSum digits L) 9=[14,3,11,0,a,b,c,d,e]) : False :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible t L a b c d e digits late canonical ha hb hc hd he word

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_surviving_nine_column_family_impossible


example
    (t L : Nat) (d : Nat → Nat)
    (late : 98≤t) (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge 6) 4 (wordPrefix (columnSum d L) 6) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors t L d late canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_six_column_four_predecessors

macro "nineAncestryOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem literal_long_iteration_path
    (k : Nat) (q : Nat → Nat) (L : Nat) (positive : 0<k)
    (admissible : Admissible L q) (room : k≤L) (n : Nat) :
    k≤(iterPairs q L n).1 ∧
    BackPath (LongEdge k) n
      (wordPrefix (iterPairs q L n).2 k) (wordPrefix q k) :=
  nineAncestryOwn[long_iteration_path] k q L positive admissible room n

#check literal_long_iteration_path
#print axioms literal_long_iteration_path

theorem literal_canonical_recent_prefix_path
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q :=
  nineAncestryOwn[canonical_recent_prefix_path] t L k n d positive past wide canonical

#check literal_canonical_recent_prefix_path
#print axioms literal_canonical_recent_prefix_path

example (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i) :=
  @OverflowCarryNormalization.iterPairs_representation n d q L k hcan hrep

#check OverflowCarryNormalization.iterPairs_representation
#print axioms OverflowCarryNormalization.iterPairs_representation

example (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :
    Admissible (iterPairs q L k).1 (iterPairs q L k).2 :=
  @CarryHistory.iterPairs_admissible q L k ha

#check CarryHistory.iterPairs_admissible
#print axioms CarryHistory.iterPairs_admissible

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) :=
  @NormalizationBridge.canonical_admissible n d L hc

#check NormalizationBridge.canonical_admissible
#print axioms NormalizationBridge.canonical_admissible

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 :=
  @DecimalWidthGrowth.numeric196_width_bounds K

#check DecimalWidthGrowth.numeric196_width_bounds
#print axioms DecimalWidthGrowth.numeric196_width_bounds

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : decimalLength n = L :=
  @DecimalQuantitativeMass.decimalLength_of_canonical n d L hc

#check DecimalQuantitativeMass.decimalLength_of_canonical
#print axioms DecimalQuantitativeMass.decimalLength_of_canonical

example (a b : Nat → Nat) (L : Nat)
    (ha : ∀ i, i < L → a i ≤ 9) (hb : ∀ i, i < L → b i ≤ 9)
    (heq : value a L = value b L) : ∀ i, i < L → a i = b i :=
  @DecimalDigits.value_injective a b L ha hb heq

#check DecimalDigits.value_injective
#print axioms DecimalDigits.value_injective

example (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b :=
  @LychrelCertificates.orbit_add n a b

#check LychrelCertificates.orbit_add
#print axioms LychrelCertificates.orbit_add

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) :
    SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k) :=
  @SevenColumnProjection.actual_longCompatible q L k ha hk0 hk

#check SevenColumnProjection.actual_longCompatible
#print axioms SevenColumnProjection.actual_longCompatible

example (q : Nat → Nat) (k : Nat) :
    (wordPrefix q k).length = k :=
  @SevenColumnProjection.prefix_length q k

#check SevenColumnProjection.prefix_length
#print axioms SevenColumnProjection.prefix_length

example (q : Nat → Nat) (L : Nat) : L ≤ nextWidth q L :=
  @Agent124.PrefixK.width_le_nextWidth q L

#check Agent124.PrefixK.width_le_nextWidth
#print axioms Agent124.PrefixK.width_le_nextWidth

example (k : Nat) (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) : projectK k q L = projectK k r L :=
  @Agent124.PrefixK.projectK_congr k q r L h

#check Agent124.PrefixK.projectK_congr
#print axioms Agent124.PrefixK.projectK_congr

example (k : Nat) (q : Nat → Nat) (L : Nat) (hL : k ≤ L) :
    projectK k q L = wordPrefix q k :=
  @Agent124.PrefixK.projectK_long k q L hL

#check Agent124.PrefixK.projectK_long
#print axioms Agent124.PrefixK.projectK_long

example
    (n a b c d e : Nat) (q : List Nat)
    (ha : a=9 ∨ a=18) (hb : b=5 ∨ b=14) (hc : c=2 ∨ c=11)
    (hd : d=8 ∨ d=17) (he : e=1 ∨ e=10)
    (path : BackPath (LongEdge 9) n [14,3,11,0,a,b,c,d,e] q) : n≤14 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound n a b c d e q ha hb hc hd he path

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnRankBound.surviving_nine_column_paths_bound

example (R : Word → Word → Prop) (p : Word) : BackPath R 0 p p :=
  @BackPath.refl R p

example (R : Word → Word → Prop) (p q z : Word) (n : Nat)
    (edge : R p q) (tail : BackPath R n q z) : BackPath R (n+1) p z :=
  @BackPath.step R p q z n edge tail

example (width : Nat) (p q : Word) :
    LongEdge width p q ↔ p.length=width ∧ SevenColumn.LongCompatible p q := Iff.rfl


example (n : Nat) (d : Nat → Nat) (L : Nat) :
    Canonical n d L ↔ (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl

example (q : Nat → Nat) (L : Nat) : iterPairs q L 0=(L,q) := rfl

example (q : Nat → Nat) (L n : Nat) :
    iterPairs q L (n+1)=
      (nextWidth (iterPairs q L n).2 (iterPairs q L n).1,
       nextColumns (iterPairs q L n).2 (iterPairs q L n).1) := rfl

example (k : Nat) (q : Nat → Nat) (L : Nat) :
    projectK k q L=wordPrefix q (min L k) := rfl

example (a b : Nat → Nat) (L : Nat)
    (ha : ∀ i,i<L → a i≤9) (hb : ∀ i,i<L → b i≤9)
    (heq : value a L=value b L) (i : Nat) (room : i<L) : a i=b i :=
  @DecimalDigits.value_injective a b L ha hb heq i room

example
    (t L k n : Nat) (d : Nat → Nat)
    (positive : 0<k) (past : n≤t) (wide : 4*k≤t-n+11)
    (canonical : Canonical (orbit 196 t) d L) :
    Canonical (orbit 196 t) d L ∧
    ∃ q : List Nat,
      BackPath (LongEdge k) n (wordPrefix (columnSum d L) k) q :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors t L k n d positive past wide canonical

#check P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry.actual_recent_prefix_predecessors

end FreshFourteenNineColumnActualAncestryAudit

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace P196.Audits.FreshFourteenFourthFourteenRankBound

example : CheckedRows P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.rankTree (fastLongPred 4) :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked

example :
    ([2,11] : List Nat).all (fun c =>
      checkInitial P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.rankTree 6 [14,3,c,14]) = true :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials

example
    (n c : Nat) (q : List Nat)
    (choice : c=2 ∨ c=11)
    (path : BackPath (LongEdge 4) n [14,3,c,14] q) : n≤6 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound n c q choice path

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked
#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials
#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound

end P196.Audits.FreshFourteenFourthFourteenRankBound

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth

set_option autoImplicit false
set_option Elab.async false

namespace P196.Audits.FreshFourteenFourthFourteenExclusion

example : ∀ t : Fin 12, ActualHead t.val≠14 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen

example
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenSecondPreviousData b s r W ∧ ActualColumns b 3≠14 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen
    b s r W supplied history

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen
#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen

end P196.Audits.FreshFourteenFourthFourteenExclusion
