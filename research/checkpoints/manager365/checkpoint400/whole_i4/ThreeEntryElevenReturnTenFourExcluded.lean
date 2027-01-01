import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenFourExcluded
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFourFreshNineExcluded

/-!
SOURCE_ONLY_UNCOMPILED.
This consumer attaches the existing public temporal descent and trace-zero
result to the SAME actual TenEntrySecond. All three original fresh origins
then contradict its supplied i=4 event. The whole previous event result is
retained first; its SAME index becomes2. The i2/count-one/global frontier
remains open. No native compilation or axiom output is claimed.
The two private seed/representation suppliers are literal083cf7 donors.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

/-- Every supplied TenEntrySecond is already a fresh original outer-ten
entry. The existing trace-zero theorem has no i=2 hypothesis. -/
theorem same_ten_entry_fresh (s r : Nat) (entry : TenEntrySecond s r) :
    TenEntrySecond s r ∧ OuterTenEntry s := by
  refine ⟨entry,?_⟩
  obtain ⟨d,canonical,columns⟩ := actual_representation s
  have outer : columnSum d (ActualWidth s) 0=10 :=
    (columns 0 canonical.1).trans entry.1.2.1
  obtain ⟨width,current,canonicals,maps,a,count,time,fresh,heads,edges,
    returnedWidth,first⟩ :=
    same_actual196_outer_ten_temporal_descent s d (ActualWidth s) canonical outer
  have zero := same_ten_exit_supplied_trace_zero s r a count entry time edges
  simpa only [zero.2] using fresh

/-- All three original fresh outer-ten alternatives contradict the SAME
supplied i=4 event. Its original width/center/map hypotheses are unchanged. -/
theorem same_ten_four_event_impossible
    (r s W L : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 4)
    (four : TenFourEventData (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
      (ActualColumns (r+2)) Q) : False := by
  have fresh := (same_ten_entry_fresh s r entry).2
  rcases fresh with nine | fourteen | eleven
  · obtain ⟨a,origin⟩ := nine
    exact same_ten_four_fresh_nine_impossible r s W L a Q B
      history entry rows event four.1 origin
  · obtain ⟨b,origin⟩ := fourteen
    exact ten_fresh_fourteen_four_impossible b s r W L 4 Q B
      origin entry rows event rfl four
  · obtain ⟨b,origin⟩ := eleven
    exact ten_fresh_eleven_impossible b s r origin entry

/-- Preserve the complete prior supplied-event refinement first.
The SAME selected event index is now forced to be 2. -/
theorem refine_supplied_ten_index_two
    (t L W r s i : Nat) (d e g : Nat → Nat)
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
        (ActualColumns (r+2)) (columnSum g W))) :
    ((((EntryHistoryData r ∧ TenEntrySecond s r ∧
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
      ActualWidth s=ActualWidth a+1))) ∧ i=2 := by
  refine ⟨refine_supplied_ten_four_fresh_nine t L W r s i d e g old held,?_⟩
  rcases held.1.2.2.2.2 with atTwo | atFour
  · exact atTwo
  · have event := held.1.2.2.2.1
    have four := held.2 atFour
    subst i
    exact False.elim (same_ten_four_event_impossible r s W L
      (columnSum g W) (columnSum e L) held.1.1 held.1.2.1
      held.1.2.2.1 event four)

/-- The already supplied entry history has one of its two original
entry routes. Both force the SAME selected interior event to be at2. -/
theorem same_supplied_entry_event_index_two
    (r W L i : Nat) (Q B : Nat → Nat)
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
        (ActualColumns (r+2)) Q) : i=2 := by
  rcases history.2.2.2.2 with fromFourteen | fromTen
  · obtain ⟨s,entry⟩ := fromFourteen
    exact fourteen s entry
  · obtain ⟨s,entry⟩ := fromTen
    rcases ten s entry with atTwo | atFour
    · exact atTwo
    · have supplied := four s entry atFour
      subst i
      exact False.elim (same_ten_four_event_impossible r s W L Q B
        history entry rows event supplied)

#print axioms same_ten_entry_fresh
#print axioms same_ten_four_event_impossible
#print axioms refine_supplied_ten_index_two

#print axioms same_supplied_entry_event_index_two

end Direct196Nongrowth.ThreeEntryElevenReturnTenFourExcluded
