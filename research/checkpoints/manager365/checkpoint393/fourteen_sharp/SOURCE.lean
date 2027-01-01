import P196.Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
import Actual196FirstHitElevenFourteenThirdCore

/-!
SOURCE_ONLY_UNCOMPILED.
This is an exact composition of the existing public original fourteen-third
interface with the supplied C4 event. It introduces no new selector, orbit
classification, fourth-column proof, or native admission.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnFourteenSharp

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.FirstHitElevenFourteenThird

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-- Necessary data at the already supplied first event. -/
def FourteenSharpAt
    (K W : Nat) (U S P R Q : Nat → Nat) : Prop :=
  S 2=16 ∧ U 2=17 ∧
  carry U (K-3)=1 ∧ carry S (K-2)=1 ∧
  P 2=14 ∧ R 2=9 ∧ Q 2=9 ∧
  carry P (W-3)=1 ∧ carry R (W-3)=1

theorem refine_supplied_fourteen_states
    (r s W : Nat) (Q : Nat → Nat)
    (entry : FourteenEntrySecond s r)
    (edge : ThreeStepElevenReturn r)
    (held : FourteenEventStates (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
      (ActualColumns (r+1)) (ActualColumns (r+2)) Q) :
    FourteenEventStates (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
      (ActualColumns (r+1)) (ActualColumns (r+2)) Q ∧
    FourteenSharpAt (ActualWidth r) W (ActualColumns (s+1))
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q := by
  refine ⟨held,?_⟩
  have originalEntry : FourteenElevenEntry r := ⟨s,entry.1⟩
  have originalThird :=
    same_fourteen_entry_eleven_return_third r originalEntry edge
  have support : ActualColumns r 2=2 ∨ ActualColumns r 2=16 :=
    originalThird.1
  obtain ⟨uLow2,uLow3,uHigh2,sLow2,sLow3,pLow2,pLow3,pHigh2,
    rLow2,rLow3,rHigh2,qLow2,pBit,rBit,modes,small,seventeen,
    eighteen,downstream⟩ := held
  have selected :
      ActualColumns r 2=16 ∧ ActualColumns (s+1) 2=17 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-3)=1 ∧
      carry (ActualColumns r) (ActualWidth r-2)=1 ∧
      ActualColumns (r+1) 2=14 := by
    rcases modes with seven | eight | nine | sixteen | seventeen | eighteen <;>
      omega
  obtain ⟨s16,u17,uInside,sHigh,p14⟩ := selected
  have following :
      ActualColumns (r+2) 2=9 ∧ Q 2=9 ∧
      carry (ActualColumns (r+1)) (W-3)=1 ∧
      carry (ActualColumns (r+2)) (W-3)=1 := by
    rcases downstream with fourteen | fifteen | sixteen | seventeen <;> omega
  exact ⟨s16,u17,uInside,sHigh,p14,following.1,following.2.1,
    following.2.2.1,following.2.2.2⟩

/-- The old C4 conclusion is first. The original r,s,W,L,i,Q,B are supplied
once, and the original three-step edge is supplied at that same r. -/
theorem refine_supplied_fourteen_event
    (r s W L i : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : FourteenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)
    (edge : ThreeStepElevenReturn r) :
    (EntryHistoryData r ∧ FourteenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i ∧
      i=2 ∧
      FourteenEventStates (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
        (ActualColumns (r+1)) (ActualColumns (r+2)) Q) ∧
    i=2 ∧
    FourteenSharpAt (ActualWidth r) W (ActualColumns (s+1))
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q := by
  have original :=
    same_fourteen_first_event r s W L i Q B history entry rows event
  refine ⟨original,original.2.2.2.2.1,?_⟩
  exact (refine_supplied_fourteen_states r s W Q entry edge
    original.2.2.2.2.2).2

/-- In a selected count-one record, the edge is supplied by its original
edge family at j=0. The enriched i and its fourteen state data are retained. -/
theorem refine_supplied_fourteen_count_one
    (r s W count i : Nat) (Q : Nat → Nat)
    (one : count=1)
    (edges : ∀ j,j<count → ThreeStepElevenReturn (r+3*j))
    (entry : FourteenEntrySecond s r)
    (held : i=2 ∧
      FourteenEventStates (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
        (ActualColumns (r+1)) (ActualColumns (r+2)) Q) :
    (i=2 ∧
      FourteenEventStates (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
        (ActualColumns (r+1)) (ActualColumns (r+2)) Q) ∧
    i=2 ∧
    FourteenSharpAt (ActualWidth r) W (ActualColumns (s+1))
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q := by
  have edge : ThreeStepElevenReturn r := by
    have zero := edges 0 (by omega)
    simpa only [Nat.mul_zero,Nat.add_zero] using zero
  exact ⟨held,held.1,
    (refine_supplied_fourteen_states r s W Q entry edge held.2).2⟩

#print axioms FourteenSharpAt
#print axioms refine_supplied_fourteen_states
#print axioms refine_supplied_fourteen_event
#print axioms refine_supplied_fourteen_count_one

end Direct196Nongrowth.ThreeEntryElevenReturnFourteenSharp
