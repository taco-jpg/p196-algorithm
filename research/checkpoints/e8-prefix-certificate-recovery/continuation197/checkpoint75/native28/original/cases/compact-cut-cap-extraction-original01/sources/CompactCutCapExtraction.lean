import CompactCapExtraction
import CompactActualCenterRoot
import Lean.PrivateName

/-! Actual cap extraction for each original cut parameter u.
No transfer of a literal core to another checker is used. The terminal
root identification retains the entire supplied actual middle trace. -/
namespace Rec0Rotation.CompactCutCapExtraction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

macro "cutCapDonorValid" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.donor_valid))
macro "cutCapCheckParts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.check_parts))
macro "cutCapZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.cut_zero))
macro "cutCapColumnStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.compact_column_step))
macro "cutCapRowMod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.row_mod))
macro "cutCapDonorMod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCapExtraction
    `Rec0Rotation.CompactCapExtraction.donor_mod))
macro "cutCapCenterWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactActualCenterRoot
    `Rec0Rotation.CompactActualCenterRoot.center_width))
macro "cutCapCenterHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactActualCenterRoot
    `Rec0Rotation.CompactActualCenterRoot.center_head))
macro "cutCapZeroTenPort" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactActualCenterRoot
    `Rec0Rotation.CompactActualCenterRoot.zero_ten_step_port))
macro "cutCapBlockStart" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactActualCenterRoot
    `Rec0Rotation.CompactActualCenterRoot.blockStart))

def cutProfileEighty (u : Nat) (C : List Nat) (r : Nat) : Time80 → Port :=
  fun i => cutPort i.val (donorPort u i.val) (coreRow u C i.val) r

def cutColumnEighty (u : Nat) (C : List Nat) (r : Nat) : Time80 → Nat :=
  fun i => digitAt (coreRow u C i.val) r

/-- The actual profiles and columns retain their original absolute-time
meaning on Fin240; the original fixed return supplies their eighty-periodicity. -/
theorem compact_check_cut_profiles_are_lifts (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) (r : Nat) :
    liftEighty (cutProfileEighty u C r) =
        (fun i : Time =>
          cutPort i.val (donorPort u i.val) (coreRow u C i.val) r) ∧
      liftEighty (cutColumnEighty u C r) =
        (fun i : Time => digitAt (coreRow u C i.val) r) := by
  constructor
  · funext i
    change cutPort (i.val%80) (donorPort u (i.val%80))
        (coreRow u C (i.val%80)) r =
      cutPort i.val (donorPort u i.val) (coreRow u C i.val) r
    have h4 : (i.val%80)%4=i.val%4 := by omega
    have h2 : (i.val%80)%2=i.val%2 := by omega
    rw [cutCapRowMod u C h i.val,cutCapDonorMod u i.val]
    all_goals simp only [cutPort,h4,h2]
  · funext i
    change digitAt (coreRow u C (i.val%80)) r=digitAt (coreRow u C i.val) r
    rw [cutCapRowMod u C h i.val]

private theorem local_flag (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) (t : Nat) (ht : t<80) :
    compactOK t (donorPort u t) (coreRow u C t)=true := by
  apply (compactOK_iff u t _).mpr
  have hf := (compactRun_snd u C 80).mp (cutCapCheckParts u C h).1 t ht
  simpa only [coreRow,compactRun_fst] using hf

/-- The exact original donor boundary and the same adjacent actual Links.
The cut parameter is not changed, and the time239-to0 seam is retained. -/
theorem compact_check_cut_cap_links (u : Nat) (C : List Nat)
    (hb : Bounded C) (hs : C.reverse=C) (h : compactCheck u C=true)
    (k : Nat) (hk : k+2 ≤ C.length) :
    cutProfileEighty u C 0=(fun i : Time80 => donorPort u i.val) ∧
      ∀ r : Nat, r<k →
        Link (liftEighty (cutProfileEighty u C r))
          (liftEighty (cutColumnEighty u C r))
          (liftEighty (cutProfileEighty u C (r+1))) := by
  constructor
  · funext i
    exact cutCapZero i.val (donorPort u i.val) (coreRow u C i.val)
      (cutCapDonorValid u i.val) (local_flag u C h i.val i.isLt)
  · intro r hr i
    let t := i.val%80
    have ht : t<80 := Nat.mod_lt _ (by decide)
    have htick : (tick i).val%80=(t+1)%80 := by
      dsimp only [tick,t]
      omega
    have hrow := capExtractRowsBounds u C hb hs t
    have hp : r+1<(coreRow u C t).length := by
      have hC : 0<C.length := by omega
      have he := CompactDonorGeometry.compactRun_length_schedule u C hC t
      change (coreRow u C t).length =
        (if t%4=1 ∨ t%4=2 then C.length-1 else C.length) at he
      split at he <;> omega
    have he := cutCapColumnStep t (donorPort u t) (coreRow u C t) r
      (cutCapDonorValid u t) hrow.1 hrow.2 hp
    have hnext : compactStep t (donorPort u t) (coreRow u C t)=
        coreRow u C (t+1) := rfl
    rw [hnext,cutCapRowMod u C h (t+1)] at he
    change Step i.val (cutPort t (donorPort u t) (coreRow u C t) r)
      (digitAt (coreRow u C t) r)
      (digitAt (coreRow u C ((tick i).val%80)) r)
      (cutPort t (donorPort u t) (coreRow u C t) (r+1))
    rw [htick]
    have hphase : i.val%4=t%4 := by dsimp only [t]; omega
    apply (capExtractStepPhase i.val _ _ _ _).mpr
    rw [hphase]
    exact (capExtractStepPhase t _ _ _ _).mp he

private theorem middle_width (u : Nat) (C : List Nat) (k : Nat)
    (hlen : C.length=2*k+5) (t : Nat) :
    (coreRow u C t).length=2*k+(centerRow t).length := by
  have hg := CompactDonorGeometry.compactRun_length_schedule
    u C (by omega : 0<C.length) t
  change (coreRow u C t).length =
    (if t%4=1 ∨ t%4=2 then C.length-1 else C.length) at hg
  by_cases ht : t%4=1 ∨ t%4=2
  · simp only [if_pos ht] at hg
    rw [cutCapCenterWidth,if_pos ht]
    omega
  · simp only [if_neg ht] at hg
    rw [cutCapCenterWidth,if_neg ht]
    omega

private theorem trace_head (u : Nat) (C : List Nat) (k : Nat)
    (hlen : C.length=2*k+5)
    (hcenter : ∀ t : Time80,
      ((compactRun u C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) (i : Time80) :
    cutColumnEighty u C k i = if i.val%2=0 then 0 else 10 := by
  have hw := middle_width u C k hlen i.val
  have hm : 0<(centerRow i.val).length := by
    rw [cutCapCenterWidth]
    split <;> omega
  have hk : k<(coreRow u C i.val).length := by omega
  have hh : ((coreRow u C i.val).drop k).take (centerRow i.val).length =
      centerRow i.val := hcenter i
  have hread :
      digitAt (((coreRow u C i.val).drop k).take (centerRow i.val).length) 0 =
        digitAt (coreRow u C i.val) k := by
    simpa only [List.drop_eq_getElem_cons hk,List.take_cons hm,digitAt,
      List.getElem?_cons_zero,Option.getD_some] using (digitAt_at hk).symm
  change digitAt (coreRow u C i.val) k = _
  calc
    digitAt (coreRow u C i.val) k =
        digitAt (((coreRow u C i.val).drop k).take (centerRow i.val).length) 0 :=
      hread.symm
    _ = digitAt (centerRow i.val) 0 := congrArg (fun X : List Nat => digitAt X 0) hh
    _ = if i.val%2=0 then 0 else 10 := cutCapCenterHead i.val

private theorem zero_ten_column_root (u : Nat) (C : List Nat) (k : Nat)
    (hb : Bounded C) (hs : C.reverse=C) (hk : k+4 ≤ C.length)
    (hcheck : compactCheck u C=true)
    (hhead : ∀ i : Time80, cutColumnEighty u C k i =
      if i.val%2=0 then 0 else 10) :
    ∃ f : Block → Bit,
      cutProfileEighty u C k=CompactVariableRoot.rootFamily f := by
  have hlinks := (compact_check_cut_cap_links u C hb hs hcheck (k+2) (by omega)).2
  let p := cutProfileEighty u C k
  let q := cutProfileEighty u C (k+1)
  let x := cutColumnEighty u C k
  have hstep (i : Time80) :
      Step i.val (p i) (x i)
        (x ⟨(i.val+1)%80,by omega⟩) (q i) :=
    actualCenterLiftedStep p q x (hlinks k (by omega)) i
  have hvalid (i : Time80) : Valid i.val (q i) :=
    (actualCenterLiftedStep q (cutProfileEighty u C (k+1+1))
      (cutColumnEighty u C (k+1)) (hlinks (k+1) (by omega)) i).1
  have hshape (i : Time80) :
      p i = if i.val%4=0 then ⟨(p i).lo,0,(p i).lo⟩
        else if i.val%4=2 then ⟨1,0,9⟩ else ⟨0,1,0⟩ := by
    let ni : Time80 := ⟨(i.val+1)%80,by omega⟩
    have hi : x i=(if i.val%2=0 then 0 else 10) := hhead i
    have hn : x ni=(if ni.val%2=0 then 0 else 10) := hhead ni
    have hn2 : ni.val%2=(i.val+1)%2 := by dsimp only [ni]; omega
    have he : Step i.val (p i) (x i) (x ni) (q i) := hstep i
    rw [hi,hn,hn2] at he
    exact cutCapZeroTenPort i.val (p i) (q i) he (hvalid i).2.1
  let f : Block → Bit := fun j =>
    ⟨(p (cutCapBlockStart j)).lo,by have hh := (hstep (cutCapBlockStart j)).1.1; omega⟩
  refine ⟨f,?_⟩
  change p=CompactVariableRoot.rootFamily f
  funext i
  have hh := hshape i
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  · have hz : cutCapBlockStart (actualCenterRootBlock i)=i := by
      apply Fin.ext
      change 4*(i.val/4)=i.val
      omega
    simpa [CompactVariableRoot.rootFamily,hc,f,hz] using hh
  · simpa [CompactVariableRoot.rootFamily,hc] using hh
  · simpa [CompactVariableRoot.rootFamily,hc] using hh
  · simpa [CompactVariableRoot.rootFamily,hc] using hh

theorem actual_cut_fixed_center_trace_is_root
    (u : Nat) (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck u C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun u C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ∃ f : Block → Bit,
      cutProfileEighty u C k=CompactVariableRoot.rootFamily f := by
  exact zero_ten_column_root u C k hb hs (by omega) hcheck
    (trace_head u C k hlen hcenter)

theorem actual_cut_fixed_center_trace_is_core
    (u : Nat) (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck u C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun u C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    Core (cutProfileEighty u C k) := by
  obtain ⟨f,hf⟩ := actual_cut_fixed_center_trace_is_root u C k hb hs hlen hcheck hcenter
  rw [hf]
  exact Core.root f

#print axioms compact_check_cut_profiles_are_lifts
#print axioms compact_check_cut_cap_links
#print axioms actual_cut_fixed_center_trace_is_root
#print axioms actual_cut_fixed_center_trace_is_core
end Rec0Rotation.CompactCutCapExtraction
