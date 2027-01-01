import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourGuard
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded

set_option autoImplicit false
set_option Elab.async false

#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.growing_nine_ten_four_pre_entry_impossible
example (J N K : Nat) (A U V X Y S : Nat → Nat)
    (aAd : Admissible J A) (growing : carry A J=1) (room : 4≤J)
    (mapped : ∀ j,j<J → nextColumns A J j=U j)
    (head : A 0=9) (second : U 1=7 ∨ U 1=16)
    (pre : TenFourPreEntryAt N K U V X Y S) : False :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.growing_nine_ten_four_pre_entry_impossible J N K A U V X Y S aAd growing room mapped head second pre
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.growing_nine_ten_four_pre_entry_impossible

#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.same_ten_four_fresh_nine_impossible
example (r s W L a : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 4)
    (pre : TenFourPreEntryAt (ActualWidth s) (ActualWidth r)
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r))
    (origin : s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
      ActualWidth s=ActualWidth a+1) : False :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.same_ten_four_fresh_nine_impossible r s W L a Q B history entry rows event pre origin
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.same_ten_four_fresh_nine_impossible

#check Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.refine_supplied_ten_four_fresh_nine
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
        (ActualColumns (r+2)) (columnSum g W))) : (((EntryHistoryData r ∧ TenEntrySecond s r ∧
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
      ActualWidth s=ActualWidth a+1)) :=
  Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.refine_supplied_ten_four_fresh_nine t L W r s i d e g old held
#print axioms Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded.refine_supplied_ten_four_fresh_nine
