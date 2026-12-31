import CompactCutCapExtraction
import CompactCoreRotation
import Lean.PrivateName

/-! Same-cut physical consequences of the finite Core obstruction.
All twenty original donor cuts are covered without changing the literal C.
The alternating column and complete middle trace remain explicit premises. -/
namespace Rec0Rotation.CompactCutActualExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactCutCapExtraction
open Rec0Rotation.CompactCoreRotation
set_option autoImplicit false
set_option Elab.async false

macro "cutActualZeroTenRoot" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutCapExtraction
    `Rec0Rotation.CompactCutCapExtraction.zero_ten_column_root))

def reversedCutProfile (u : Nat) (C : List Nat) (k i : Nat) : Time80 → Port :=
  cutProfileEighty u C (k-i)

def reversedCutColumn (u : Nat) (C : List Nat) (k i : Nat) : Time80 → Nat :=
  cutColumnEighty u C (k-(i+1))

theorem compact_check_reversed_cut_path
    (u : Nat) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hcheck : compactCheck u C=true) (k : Nat) (hk : k+2≤C.length) :
    reversedCutProfile u C k 0=cutProfileEighty u C k ∧
      Path k (reversedCutProfile u C k) (reversedCutColumn u C k) ∧
      liftEighty (reversedCutProfile u C k k)=
        liftEighty (fun t : Time80 => donorPort u t.val) := by
  obtain ⟨hzero,hlinks⟩ := compact_check_cut_cap_links u C hb hs hcheck k hk
  refine ⟨?_,?_,?_⟩
  · simp only [reversedCutProfile,Nat.sub_zero]
  · intro i hi
    have hr : k-(i+1)<k := by omega
    have he : k-(i+1)+1=k-i := by omega
    simpa only [reversedCutProfile,reversedCutColumn,he] using hlinks (k-(i+1)) hr
  · simpa only [reversedCutProfile,Nat.sub_self,hzero]

theorem no_compact_cut_core_cap
    (u : Fin 20) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2≤C.length) (hcore : Core (cutProfileEighty u.val C k)) :
    ¬ compactCheck u.val C=true := by
  intro hcheck
  obtain ⟨hstart,hpath,hend⟩ :=
    compact_check_reversed_cut_path u.val C hb hs hcheck k hk
  have hc : Core (reversedCutProfile u.val C k 0) := by
    rw [hstart]
    exact hcore
  exact (no_finite_core_to_cut_donor_path u k
    (reversedCutProfile u.val C k) (reversedCutColumn u.val C k) hc hpath) hend

theorem no_compact_cut_alternating_zero_ten
    (u : Fin 20) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+4≤C.length)
    (hhead : ∀ i : Time80, cutColumnEighty u.val C k i =
      if i.val%2=0 then 0 else 10) :
    ¬ compactCheck u.val C=true := by
  intro hcheck
  obtain ⟨f,hf⟩ := cutActualZeroTenRoot u.val C k hb hs hk hcheck hhead
  have hc : Core (cutProfileEighty u.val C k) := by
    rw [hf]
    exact Core.root f
  exact no_compact_cut_core_cap u C hb hs k (by omega) hc hcheck

theorem no_compact_cut_fixed_center_trace
    (u : Fin 20) (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5)
    (hcenter : ∀ t : Time80,
      ((compactRun u.val C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ¬ compactCheck u.val C=true := by
  intro hcheck
  have hc := actual_cut_fixed_center_trace_is_core u.val C k hb hs hlen hcheck hcenter
  exact no_compact_cut_core_cap u C hb hs k (by omega) hc hcheck

#print axioms compact_check_reversed_cut_path
#print axioms no_compact_cut_core_cap
#print axioms no_compact_cut_alternating_zero_ten
#print axioms no_compact_cut_fixed_center_trace
end Rec0Rotation.CompactCutActualExclusion
