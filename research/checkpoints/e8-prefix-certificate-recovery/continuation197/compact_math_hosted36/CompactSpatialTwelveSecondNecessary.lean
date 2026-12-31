import CompactSpatialTwelveExtensionNecessary
import Lean.PrivateName

/-! Necessary data for an actual second incoming column.
A, B and L initially vary over the full Time240 frame. The same phase11-to-
next0 seam forces A=1, without assuming the first-cap feasibility bounds.
No complete outer profile or donor attachment is postulated. -/
namespace Rec0Rotation.CompactSpatialTwelveSecondNecessary
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelvePorts
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Lean in
macro "twelveSecondOriginalPhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase)
open Lean in
macro "twelveSecondOriginalIndexPhase" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveExtensionNecessary
    `Rec0Rotation.CompactSpatialTwelveExtensionNecessary.index_phase)
open Lean in
macro "twelveSecondOriginalIndexTick" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialTwelveExtensionNecessary
    `Rec0Rotation.CompactSpatialTwelveExtensionNecessary.index_tick)

private theorem bit_values (e : Fin 2) : e.val=0 ∨ e.val=1 := by
  have he:=e.isLt
  omega

private theorem block_at (j : TwelveBlock) (r : Phase12) :
    block (atTime j r)=j := by
  apply Fin.ext
  have hr:=r.isLt
  dsimp only [block,atTime]
  omega

private theorem phase_at (j : TwelveBlock) (r : Phase12) :
    phase (atTime j r)=r := by
  apply Fin.ext
  change (atTime j r).val%12=r.val
  exact twelveSecondOriginalIndexPhase j r

private theorem second_step_at (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    {p : Profile} {x : Column} (h : Link p x (capProfile A B L))
    (j : TwelveBlock) (r : Phase12) :
    Step r.val (p (atTime j r)) (x (atTime j r))
      (x (if r.val=11 then atTime (nextBlock j) 0 else atTime j (nextPhase r)))
      (sourcePort (A j) (A (nextBlock j)) (B j) (L (atTime j r)) r) := by
  have hs : Step (atTime j r).val (p (atTime j r)) (x (atTime j r))
      (x (tick (atTime j r))) (capProfile A B L (atTime j r)) := h (atTime j r)
  have hfour : (atTime j r).val%4=r.val%4 := by
    dsimp only [atTime]
    omega
  have hp := (twelveSecondOriginalPhase (atTime j r).val
    (p (atTime j r)) (capProfile A B L (atTime j r))
    (x (atTime j r)) (x (tick (atTime j r)))).mp hs
  have hq : Step (r.val%4) (p (atTime j r)) (x (atTime j r))
      (x (tick (atTime j r)))
      (sourcePort (A j) (A (nextBlock j)) (B j) (L (atTime j r)) r) := by
    simpa only [capProfile,block_at,phase_at,hfour] using hp
  have hf := (twelveSecondOriginalPhase r.val (p (atTime j r))
    (sourcePort (A j) (A (nextBlock j)) (B j) (L (atTime j r)) r)
    (x (atTime j r)) (x (tick (atTime j r)))).mpr hq
  have htick := twelveSecondOriginalIndexTick j r
  simpa only [htick] using hf

private theorem scalar_anchor_two (l2 : Fin 2) (p : Port) (x y : Nat)
    (h : Step 2 p x y ⟨l2.val,1,4-l2.val⟩) : x=3+9*l2.val := by
  rcases bit_values l2 with hl | hl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,hl] at h ⊢ <;> omega

private theorem scalar_first (a l0 l2 : Fin 2) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨l0.val,a.val,3-a.val+l0.val⟩)
    (h1 : Step 1 p1 x1 x2 ⟨0,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨l2.val,1,4-l2.val⟩) :
    l2.val=1 ∧ x0=3+9*l0.val ∧ x1=6 ∧ x2=12 := by
  have hx2 := scalar_anchor_two l2 p2 x2 x3 h2
  rcases bit_values a with ha | ha <;>
    rcases bit_values l0 with hl0 | hl0 <;>
    rcases bit_values l2 with hl2 | hl2 <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,ha,hl0,hl2] at h0 h1 hx2 ⊢ <;> omega

/-- Both an=0 cases, including f=1, are excluded by the SAME next-block head. -/
private theorem scalar_tail (an f z : Fin 2) (p10 p11 : Port)
    (x10 x11 xn : Nat)
    (h10 : Step 10 p10 x10 x11 ⟨f.val,0,5*an.val-f.val⟩)
    (h11 : Step 11 p11 x11 xn ⟨1-an.val,0,0⟩)
    (hn : xn=3+9*z.val) :
    an.val=1 ∧ z.val=1 ∧ x11=6 ∧
      p11.lo=0 ∧ p11.hi=0 ∧ p11.delay=0 := by
  have hp : p11.lo=0 ∨ p11.lo=1 := by
    have hb : p11.lo≤1 := h11.1.1
    omega
  rcases bit_values an with ha | ha <;>
    rcases bit_values f with hf | hf <;>
    rcases bit_values z with hz | hz <;>
    rcases hp with hl | hl <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,ha,hf,hz,hl] at h10 h11 hn ⊢ <;> omega

private theorem scalar_head_port (p : Port)
    (h : Step 0 p 12 6 ⟨1,1,3⟩) :
    p.hi=1 ∧ p.delay=2+p.lo := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,W20ScalarT240.clock,
    W20ScalarT240.advance] at h
  omega

private theorem first_at (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    {p : Profile} {x : Column} (h : Link p x (capProfile A B L))
    (j : TwelveBlock) :
    (L (atTime j 2)).val=1 ∧
    x (atTime j 0)=3+9*(L (atTime j 0)).val ∧
    x (atTime j 1)=6 ∧ x (atTime j 2)=12 := by
  apply scalar_first (A j) (L (atTime j 0)) (L (atTime j 2))
    (p (atTime j 0)) (p (atTime j 1)) (p (atTime j 2))
    (x (atTime j 0)) (x (atTime j 1)) (x (atTime j 2)) (x (atTime j 3))
  · simpa [sourcePort,nextPhase] using second_step_at A B L h j 0
  · simpa [sourcePort,nextPhase] using second_step_at A B L h j 1
  · simpa [sourcePort,nextPhase] using second_step_at A B L h j 2

private theorem tail_at (A B : TwelveBlock → Fin 2) (L : Time → Fin 2)
    {p : Profile} {x : Column} (h : Link p x (capProfile A B L))
    (j : TwelveBlock) :
    (A (nextBlock j)).val=1 ∧ (L (atTime (nextBlock j) 0)).val=1 ∧
    x (atTime j 11)=6 ∧ (p (atTime j 11)).lo=0 ∧
    (p (atTime j 11)).hi=0 ∧ (p (atTime j 11)).delay=0 := by
  apply scalar_tail (A (nextBlock j)) (L (atTime j 10))
    (L (atTime (nextBlock j) 0)) (p (atTime j 10)) (p (atTime j 11))
    (x (atTime j 10)) (x (atTime j 11)) (x (atTime (nextBlock j) 0))
  · simpa [sourcePort,nextPhase] using second_step_at A B L h j 10
  · simpa [sourcePort,nextPhase] using second_step_at A B L h j 11
  · exact (first_at A B L h (nextBlock j)).2.1

private def previousBlock (j : TwelveBlock) : TwelveBlock :=
  ⟨(j.val+19)%20,by omega⟩

private theorem next_previous (j : TwelveBlock) :
    nextBlock (previousBlock j)=j := by
  apply Fin.ext
  have hj:=j.isLt
  dsimp only [nextBlock,previousBlock]
  omega

/-- An actual incoming Link forces A=1; no first-cap feasibility premise is
added. The actual column, both interface carries and the cyclic tail remain
attached to the SAME original p/x history. B and the other low bits are free
of additional conclusions in this theorem. -/
theorem second_incoming_forced_data
    (A B : TwelveBlock → Fin 2) (L : Time → Fin 2) (p : Profile) (x : Column)
    (h : Link p x (capProfile A B L)) :
    A=(fun _ => 1) ∧
    ∀ j : TwelveBlock,
      (L (atTime j 0)).val=1 ∧ (L (atTime j 2)).val=1 ∧
      x (atTime j 0)=12 ∧ x (atTime j 1)=6 ∧ x (atTime j 2)=12 ∧
      x (atTime j 11)=6 ∧ (p (atTime j 0)).hi=1 ∧
      (p (atTime j 0)).delay=2+(p (atTime j 0)).lo ∧
      (p (atTime j 11)).lo=0 ∧ (p (atTime j 11)).hi=0 ∧
      (p (atTime j 11)).delay=0 := by
  have ha (j : TwelveBlock) : (A j).val=1 := by
    have ht := (tail_at A B L h (previousBlock j)).1
    simpa only [next_previous] using ht
  have hl0 (j : TwelveBlock) : (L (atTime j 0)).val=1 := by
    have ht := (tail_at A B L h (previousBlock j)).2.1
    simpa only [next_previous] using ht
  constructor
  · funext j
    exact Fin.ext (ha j)
  · intro j
    have hf := first_at A B L h j
    have ht := tail_at A B L h j
    have hx0 : x (atTime j 0)=12 := by
      simpa only [hl0 j] using hf.2.1
    have hs := second_step_at A B L h j 0
    have hp : Step 0 (p (atTime j 0)) 12 6 ⟨1,1,3⟩ := by
      simpa [sourcePort,nextPhase,ha j,hl0 j,hx0,hf.2.2.1] using hs
    have hd := scalar_head_port (p (atTime j 0)) hp
    exact ⟨hl0 j,hf.1,hx0,hf.2.2.1,hf.2.2.2,ht.2.2.1,
      hd.1,hd.2,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2⟩

#print axioms second_incoming_forced_data
end Rec0Rotation.CompactSpatialTwelveSecondNecessary
