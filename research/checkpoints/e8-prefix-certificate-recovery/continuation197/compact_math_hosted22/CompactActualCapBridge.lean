import CompactCapExtraction
import CompactRootCapFramework

/-! The actual Compact cuts, read from the inner cut back to the donor.
The final obstruction is conditional on the framework's Core safety theorem.
No terminal center identification is inferred. -/
namespace Rec0Rotation.CompactActualCapBridge
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false

def reversedProfile (C : List Nat) (k i : Nat) : Time80 → Port :=
  profileEighty C (k-i)

def reversedColumn (C : List Nat) (k i : Nat) : Time80 → Nat :=
  columnEighty C (k-(i+1))

theorem compact_check_reversed_cap_path (C : List Nat) (hb : Bounded C)
    (hs : C.reverse=C) (h : compactCheck 0 C=true)
    (k : Nat) (hk : k+2 ≤ C.length) :
    reversedProfile C k 0=profileEighty C k ∧
      Path k (reversedProfile C k) (reversedColumn C k) ∧
      liftEighty (reversedProfile C k k)=zeroDonorProfile := by
  obtain ⟨hzero,hlinks⟩ := compact_check_cap_links C hb hs h k hk
  refine ⟨?_,?_,?_⟩
  · simp only [reversedProfile,Nat.sub_zero]
  · intro i hi
    have hr : k-(i+1)<k := by omega
    have he : k-(i+1)+1=k-i := by omega
    simpa only [reversedProfile,reversedColumn,he] using hlinks (k-(i+1)) hr
  · simpa only [reversedProfile,Nat.sub_self] using hzero

theorem compact_check_core_cap_impossible
    (hall : ∀ (n : Nat) (p : Time80 → Port), Core p → Safe p n)
    (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2 ≤ C.length)
    (hcore : Core (profileEighty C k)) :
    ¬ (compactCheck 0 C=true) := by
  intro h
  obtain ⟨hstart,hpath,hend⟩ :=
    compact_check_reversed_cap_path C hb hs h k hk
  exact (hall k (profileEighty C k) hcore
    (reversedProfile C k) (reversedColumn C k) hstart hpath) hend

#print axioms compact_check_reversed_cap_path
#print axioms compact_check_core_cap_impossible
end Rec0Rotation.CompactActualCapBridge
