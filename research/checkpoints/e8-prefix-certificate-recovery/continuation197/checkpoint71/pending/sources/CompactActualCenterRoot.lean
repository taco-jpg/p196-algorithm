import CompactCapExtraction
import CompactVariableRoot
import CompactRootCapFramework
import Lean.PrivateName

/-! Identification of an actual fixed-center trace with a variable root.
All rows and both carry fields are taken at the original Compact epoch.
The phase-zero inlet remains an arbitrary binary block word. -/
namespace Rec0Rotation.CompactActualCenterRoot
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

macro "actualCenterLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))
macro "actualCenterRootBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactVariableRoot
    `Rec0Rotation.CompactVariableRoot.block))

private theorem center_width (t : Nat) :
    (centerRow t).length = if t%4=1 ∨ t%4=2 then 4 else 5 := by
  have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases hc with hc|hc|hc|hc <;> simp [centerRow,hc]

private theorem center_head (t : Nat) :
    digitAt (centerRow t) 0 = if t%2=0 then 0 else 10 := by
  have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  have h2 : t%2=(t%4)%2 := by omega
  rcases hc with hc|hc|hc|hc <;> simp_all [centerRow,digitAt]

private theorem actual_middle_width (C : List Nat) (k : Nat)
    (hlen : C.length=2*k+5) (t : Nat) :
    (coreRow 0 C t).length=2*k+(centerRow t).length := by
  have hg := CompactDonorGeometry.compactRun_length_schedule
    0 C (by omega : 0<C.length) t
  change (coreRow 0 C t).length =
    (if t%4=1 ∨ t%4=2 then C.length-1 else C.length) at hg
  by_cases ht : t%4=1 ∨ t%4=2
  · simp only [if_pos ht] at hg
    rw [center_width,if_pos ht]
    omega
  · simp only [if_neg ht] at hg
    rw [center_width,if_neg ht]
    omega

private theorem trace_head (C : List Nat) (k : Nat)
    (hlen : C.length=2*k+5)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) (i : Time80) :
    columnEighty C k i = if i.val%2=0 then 0 else 10 := by
  have hw := actual_middle_width C k hlen i.val
  have hm : 0<(centerRow i.val).length := by
    rw [center_width]
    split <;> omega
  have hk : k<(coreRow 0 C i.val).length := by omega
  have hh : ((coreRow 0 C i.val).drop k).take (centerRow i.val).length =
      centerRow i.val := hcenter i
  have hread :
      digitAt (((coreRow 0 C i.val).drop k).take (centerRow i.val).length) 0 =
        digitAt (coreRow 0 C i.val) k := by
    simpa only [List.drop_eq_getElem_cons hk,List.take_cons hm,digitAt,
      List.getElem?_cons_zero,Option.getD_some] using (digitAt_at hk).symm
  change digitAt (coreRow 0 C i.val) k = _
  calc
    digitAt (coreRow 0 C i.val) k =
        digitAt (((coreRow 0 C i.val).drop k).take (centerRow i.val).length) 0 :=
      hread.symm
    _ = digitAt (centerRow i.val) 0 := congrArg (fun X : List Nat => digitAt X 0) hh
    _ = if i.val%2=0 then 0 else 10 := center_head i.val

private theorem zero_ten_step_port (t : Nat) (p q : Port)
    (hstep : Step t p (if t%2=0 then 0 else 10)
      (if (t+1)%2=0 then 0 else 10) q)
    (hq : q.hi ≤ 1) :
    p = if t%4=0 then ⟨p.lo,0,p.lo⟩
      else if t%4=2 then ⟨1,0,9⟩ else ⟨0,1,0⟩ := by
  rcases p with ⟨l,h,d⟩
  rcases q with ⟨u,v,e⟩
  have hl : l≤1 := hstep.1.1
  change v≤1 at hq
  have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  have hlc : l=0 ∨ l=1 := by omega
  have hvc : v=0 ∨ v=1 := by omega
  have h2 : t%2=(t%4)%2 := by omega
  have hn : (t+1)%2=(t%4+1)%2 := by omega
  rcases hc with hc|hc|hc|hc <;>
    rcases hlc with hlc|hlc <;> rcases hvc with hvc|hvc
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
      W20ScalarT240.clock,W20ScalarT240.advance,
      h2,hn,hc,hlc,hvc] at hstep
  all_goals
    simp [hc,hlc,Port.mk.injEq]
  all_goals omega

private def blockStart (j : Block) : Time80 := ⟨4*j.val,by omega⟩

private theorem actual_zero_ten_column_root (C : List Nat) (k : Nat)
    (hb : Bounded C) (hs : C.reverse=C) (hk : k+4 ≤ C.length)
    (hcheck : compactCheck 0 C=true)
    (hhead : ∀ i : Time80, columnEighty C k i =
      if i.val%2=0 then 0 else 10) :
    ∃ f : Block → Bit,
      profileEighty C k=CompactVariableRoot.rootFamily f := by
  have hlinks := (compact_check_cap_links C hb hs hcheck (k+2) (by omega)).2
  let p := profileEighty C k
  let q := profileEighty C (k+1)
  let x := columnEighty C k
  have hstep (i : Time80) :
      Step i.val (p i) (x i)
        (x ⟨(i.val+1)%80,by omega⟩) (q i) :=
    actualCenterLiftedStep p q x (hlinks k (by omega)) i
  have hvalid (i : Time80) : Valid i.val (q i) :=
    (actualCenterLiftedStep q (profileEighty C (k+1+1))
      (columnEighty C (k+1)) (hlinks (k+1) (by omega)) i).1
  have hshape (i : Time80) :
      p i = if i.val%4=0 then ⟨(p i).lo,0,(p i).lo⟩
        else if i.val%4=2 then ⟨1,0,9⟩ else ⟨0,1,0⟩ := by
    let ni : Time80 := ⟨(i.val+1)%80,by omega⟩
    have hi : x i=(if i.val%2=0 then 0 else 10) := hhead i
    have hn : x ni=(if ni.val%2=0 then 0 else 10) := hhead ni
    have hn2 : ni.val%2=(i.val+1)%2 := by dsimp only [ni]; omega
    have he : Step i.val (p i) (x i) (x ni) (q i) := hstep i
    rw [hi,hn,hn2] at he
    exact zero_ten_step_port i.val (p i) (q i) he (hvalid i).2.1
  let f : Block → Bit := fun j =>
    ⟨(p (blockStart j)).lo,by have hh := (hstep (blockStart j)).1.1; omega⟩
  refine ⟨f,?_⟩
  change p=CompactVariableRoot.rootFamily f
  funext i
  have hh := hshape i
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  · have hz : blockStart (actualCenterRootBlock i)=i := by
      apply Fin.ext
      change 4*(i.val/4)=i.val
      omega
    simpa [CompactVariableRoot.rootFamily,hc,f,hz] using hh
  · simpa [CompactVariableRoot.rootFamily,hc] using hh
  · simpa [CompactVariableRoot.rootFamily,hc] using hh
  · simpa [CompactVariableRoot.rootFamily,hc] using hh

/-- The literal middle trace is read from the actual original rows.
Its actual carry interface is a variable root; the phase-zero word is not fixed. -/
theorem actual_fixed_center_trace_is_root
    (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck 0 C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ∃ f : Block → Bit,
      profileEighty C k=CompactVariableRoot.rootFamily f := by
  exact actual_zero_ten_column_root C k hb hs (by omega) hcheck
    (trace_head C k hlen hcenter)

/-- Membership in the finite Core families concerns this same computed cut. -/
theorem actual_fixed_center_trace_is_core
    (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck 0 C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    Core (profileEighty C k) := by
  obtain ⟨f,hf⟩ := actual_fixed_center_trace_is_root C k hb hs hlen hcheck hcenter
  rw [hf]
  exact Core.root f

#print axioms actual_fixed_center_trace_is_root
#print axioms actual_fixed_center_trace_is_core
end Rec0Rotation.CompactActualCenterRoot
