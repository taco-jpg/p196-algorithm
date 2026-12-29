import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedDAGCoverage
import Init.Data.List.TakeDrop

/-! Core data and logical adapters for the partitioned high-three prefix certificate.
All six data declarations and five proof bodies are retained from d2dd6619.
Private helper visibility is promoted solely for cross-module references.
No finite computation or new inverse query is performed by this partitioning.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighThreePrefixRows

def highThreeTargetPrefix : List Nat := [10,6,5,4,5,6,6,12]

def highThreePredecessorsLow : List (List Nat) := [
  [1,1,11,5,6,1,16,8],
  [1,1,11,5,6,6,6,9],
  [1,1,15,10,11,5,16,8],
  [1,1,15,15,1,1,16,8],
  [1,1,15,15,1,6,6,9],
  [1,1,15,15,5,11,11,9],
  [1,1,15,15,5,11,11,8],
  [1,6,5,11,1,1,16,8],
  [1,6,5,11,1,6,6,9],
  [1,6,5,11,5,11,11,9],
  [1,6,5,11,5,11,11,8]]

def highThreePredecessorsHigh : List (List Nat) := [
  [5,11,10,10,11,5,16,8],
  [5,11,10,10,15,11,1,9],
  [5,11,10,10,15,15,11,4],
  [5,11,10,10,15,15,11,9],
  [5,11,10,10,15,15,11,8],
  [5,11,10,10,15,15,15,18],
  [5,11,10,15,1,1,16,8],
  [5,11,10,15,1,6,6,9],
  [5,11,10,15,5,11,11,9],
  [5,11,10,15,5,11,11,8],
  [5,11,15,5,6,6,6,9]]

def highThreePredecessorRows : Nat → List (List Nat)
  | 0 => highThreePredecessorsLow
  | _+1 => highThreePredecessorsHigh

def phase26PrefixPossible (ys : List Nat) : Bool :=
  decide (prefixPreimages ys [] 0 0 0 0 0≠[] ∨
    prefixPreimages ys [] 0 0 0 1 0≠[])

theorem hi3_raw_cover_of_ports
    (ys seed : List Nat) (l i r s p : Nat) (P : List Nat → Prop)
    (hCover : PrefixPortCover ys seed l i r s p (fun row => P row.1)) :
    ∀ xs, xs∈prefixPreimages ys seed l i r s p → P xs := by
  intro xs hxs
  have hMapped :
      xs∈(prefixPreimagesWithPorts ys seed l i r s p).map (fun row => row.1) := by
    rw [prefix_preimages_with_ports_forget]
    exact hxs
  obtain ⟨row,hrow,hEqual⟩ := List.mem_map.mp hMapped
  exact Eq.mp (congrArg P hEqual) (hCover row hrow)

#print axioms hi3_raw_cover_of_ports

theorem hi3_raw_empty_of_ports
    (ys seed : List Nat) (l i r s p : Nat)
    (hCover : PrefixPortCover ys seed l i r s p (fun _ => False)) :
    prefixPreimages ys seed l i r s p=[] := by
  have hEmpty := hi3_raw_cover_of_ports ys seed l i r s p
    (fun _ => False) hCover
  cases hList : prefixPreimages ys seed l i r s p with
  | nil => rfl
  | cons xs rest =>
    have hMember : xs∈prefixPreimages ys seed l i r s p := by
      rw [hList]
      exact List.mem_cons.mpr (Or.inl rfl)
    exact False.elim (hEmpty xs hMember)

#print axioms hi3_raw_empty_of_ports

theorem hi3_filter_check_of_ports
    (ys seed : List Nat) (l i r s p : Nat)
    (rows : List (List Nat)) (test : List Nat → Bool)
    (hCover : PrefixPortCover ys seed l i r s p
      (fun row => test row.1=true → row.1∈rows)) :
    ((prefixPreimages ys seed l i r s p).filter test).all
      (fun xs => decide (xs∈rows))=true := by
  apply List.all_eq_true.mpr
  intro xs hxs
  have hParts := List.mem_filter.mp hxs
  have hRaw := hi3_raw_cover_of_ports ys seed l i r s p
    (fun word => test word=true → word∈rows) hCover
  exact decide_eq_true (hRaw xs hParts.1 hParts.2)

#print axioms hi3_filter_check_of_ports

theorem hi3_row_of_empty
    (ys : List Nat) (rows : List (List Nat))
    (hZero : prefixPreimages ys [] 0 0 0 0 0=[])
    (hOne : prefixPreimages ys [] 0 0 0 1 0=[]) :
    phase26PrefixPossible ys=true → ys∈rows := by
  intro hTrue
  have hPossible : prefixPreimages ys [] 0 0 0 0 0≠[] ∨
      prefixPreimages ys [] 0 0 0 1 0≠[] := of_decide_eq_true hTrue
  rcases hPossible with hPossible | hPossible
  · exact False.elim (hPossible hZero)
  · exact False.elim (hPossible hOne)

#print axioms hi3_row_of_empty

theorem hi3_cover_false_elim
    (ys seed : List Nat) (l i r s p : Nat) (P : EndpointRow → Prop)
    (hCover : PrefixPortCover ys seed l i r s p (fun _ => False)) :
    PrefixPortCover ys seed l i r s p P := by
  intro row hrow
  exact False.elim (hCover row hrow)

#print axioms hi3_cover_false_elim

abbrev hi3_outer_pred (s : Nat) (prefix : List Nat)
    (row : EndpointRow) : Prop :=
  phase26PrefixPossible (prefix++row.1)=true →
    prefix++row.1∈highThreePredecessorRows s

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
