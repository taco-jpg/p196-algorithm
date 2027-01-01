import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourGuard
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenSecond
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenFourExcluded
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded

set_option autoImplicit false
set_option Elab.async false

example (s r : Nat) (entry : TenEntrySecond s r) : TenEntrySecond s r ∧ OuterTenEntry s :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_ten_entry_fresh s r entry
#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_ten_entry_fresh
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_ten_entry_fresh

example (r s W L : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 4)
    (four : TenFourEventData (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
      (ActualColumns (r+2)) Q) : False :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_ten_four_event_impossible r s W L Q B history entry rows event four
#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_ten_four_event_impossible
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_ten_four_event_impossible

example (t L W r s i : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (held : (EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) (columnSum e L) ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) (columnSum g W))) : ((((EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) (columnSum e L) ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W) i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) (columnSum g W))) ∧
    (i=4 → TenFourSharpAt W
      (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W))) ∧
    (i=4 → ∀ a,¬(s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1))) ∧ i=2 :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.refine_supplied_ten_index_two t L W r s i d e g old held
#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.refine_supplied_ten_index_two
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.refine_supplied_ten_index_two

example (r W L i : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)
    (fourteen : ∀ s,FourteenEntrySecond s r → i=2)
    (ten : ∀ s,TenEntrySecond s r → i=2 ∨ i=4)
    (four : ∀ s,TenEntrySecond s r → i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) Q) : i=2 :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_supplied_entry_event_index_two r W L i Q B history rows event fourteen ten four
#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_supplied_entry_event_index_two
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded.same_supplied_entry_event_index_two
