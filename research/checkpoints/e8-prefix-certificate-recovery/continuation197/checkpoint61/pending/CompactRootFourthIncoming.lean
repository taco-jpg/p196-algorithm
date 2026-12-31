import CompactRootOneThirdLayer
import Lean.PrivateName

/-! The actual fourth incoming column, after the accepted word constraints.
The same Link supplies the next block's first value and the remaining carry. -/
namespace Rec0Rotation.CompactRootFourthIncoming
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootOneThirdLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "rootFourthBlocks" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootOneThirdLayer
    `Rec0Rotation.CompactRootOneThirdLayer.fourth_at_blocks))
macro "rootFourthStart" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootOneThirdLayer
    `Rec0Rotation.CompactRootOneThirdLayer.fourth_start_constraints))
macro "rootFourthIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootOneThirdLayer
    `Rec0Rotation.CompactRootOneThirdLayer.index))
macro "rootFourthNextBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootOneThirdLayer
    `Rec0Rotation.CompactRootOneThirdLayer.nextBlock))
macro "rootFourthPhaseIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootOneThirdLayer
    `Rec0Rotation.CompactRootOneThirdLayer.phase_index))
macro "rootFourthBlockIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootOneThirdLayer
    `Rec0Rotation.CompactRootOneThirdLayer.block_index))
macro "rootFourthExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))

private theorem fixed_four_steps (p0 p1 p2 p3 : Port) (x1 x2 x3 : Nat)
    (hs :
      Step 0 p0 9 x1 ⟨1,0,3⟩ ∧
      Step 1 p1 x1 x2 ⟨1,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨0,0,5⟩ ∧
      Step 3 p3 x3 9 ⟨1,1,0⟩) :
    x1=12 ∧ x2=5 ∧ x3=14 ∧
    p0=⟨1,0,0⟩ ∧ p1=⟨0,1,0⟩ ∧
    p2=⟨p2.lo,0,9-p2.lo⟩ ∧ p3=⟨0,1,0⟩ := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  have hx1 : x1=12 := by omega
  have hx2 : x2=5 := by omega
  have hx3 : x3=14 := by omega
  subst x1
  subst x2
  subst x3
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_⟩
  all_goals congr 1 <;> (try dsimp only) <;> omega

private theorem fixed_incoming (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0)))) :
    ∃ v : Block → Bit, p=fourthProfile v ∧ x=fourthColumn := by
  have hs (j : Block) := rootFourthBlocks
    (fun _ => 0) (fun _ => 1) (fun _ => 0) p x h j
  have hx (j : Block) : x (rootFourthIndex j 0)=9 := by
    have hh := rootFourthStart (0 : Bit) (0 : Bit) (1 : Bit) (0 : Bit)
      _ _ _ _ _ _ _ ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
    exact hh.2.2.2.1 rfl
  let v : Block → Bit := fun j =>
    ⟨(p (rootFourthIndex j 2)).lo,by have hh := (hs j).2.2.1.1.1; omega⟩
  have hf (j : Block) := fixed_four_steps
    (p (rootFourthIndex j 0)) (p (rootFourthIndex j 1))
    (p (rootFourthIndex j 2)) (p (rootFourthIndex j 3))
    (x (rootFourthIndex j 1)) (x (rootFourthIndex j 2))
    (x (rootFourthIndex j 3))
    (by simpa only [hx j,hx (rootFourthNextBlock j)] using hs j)
  refine ⟨v,?_,?_⟩
  · apply rootFourthExt
    · intro j
      change p (rootFourthIndex j 0)=fourthProfile v (rootFourthIndex j 0)
      simpa only [fourthProfile,rootFourthPhaseIndex,rootFourthBlockIndex,v]
        using (hf j).2.2.2.1
    · intro j
      change p (rootFourthIndex j 1)=fourthProfile v (rootFourthIndex j 1)
      simpa only [fourthProfile,rootFourthPhaseIndex,rootFourthBlockIndex,v]
        using (hf j).2.2.2.2.1
    · intro j
      change p (rootFourthIndex j 2)=fourthProfile v (rootFourthIndex j 2)
      simpa only [fourthProfile,rootFourthPhaseIndex,rootFourthBlockIndex,v]
        using (hf j).2.2.2.2.2.1
    · intro j
      change p (rootFourthIndex j 3)=fourthProfile v (rootFourthIndex j 3)
      simpa only [fourthProfile,rootFourthPhaseIndex,rootFourthBlockIndex,v]
        using (hf j).2.2.2.2.2.2
  · apply rootFourthExt
    · intro j
      change x (rootFourthIndex j 0)=fourthColumn (rootFourthIndex j 0)
      simpa only [fourthColumn,rootFourthPhaseIndex] using hx j
    · intro j
      change x (rootFourthIndex j 1)=fourthColumn (rootFourthIndex j 1)
      simpa only [fourthColumn,rootFourthPhaseIndex] using (hf j).1
    · intro j
      change x (rootFourthIndex j 2)=fourthColumn (rootFourthIndex j 2)
      simpa only [fourthColumn,rootFourthPhaseIndex] using (hf j).2.1
    · intro j
      change x (rootFourthIndex j 3)=fourthColumn (rootFourthIndex j 3)
      simpa only [fourthColumn,rootFourthPhaseIndex] using (hf j).2.2.1

/-- A complete incoming original Link forces both the inner words and the
actual outer profile/column. The remaining bit is its actual phase-two carry. -/
theorem fourth_actual_incoming_iff (d e l : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty (oneThirdProfile d e l)) ↔
      (∀ j, d j=0 ∧ e j=1 ∧ l j=0) ∧
      ∃ v : Block → Bit, p=fourthProfile v ∧ x=fourthColumn := by
  constructor
  · intro h
    have hw := fourth_link_forces_zero_word d e l p x h
    have hd : d=(fun _ => 0) := funext (fun j => (hw j).1)
    have he : e=(fun _ => 1) := funext (fun j => (hw j).2.1)
    have hl : l=(fun _ => 0) := funext (fun j => (hw j).2.2)
    obtain ⟨v,hp,hx⟩ := fixed_incoming p x
      (by simpa only [hd,he,hl] using h)
    exact ⟨hw,v,hp,hx⟩
  · rintro ⟨hw,v,rfl,rfl⟩
    have hd : d=(fun _ => 0) := funext (fun j => (hw j).1)
    have he : e=(fun _ => 1) := funext (fun j => (hw j).2.1)
    have hl : l=(fun _ => 0) := funext (fun j => (hw j).2.2)
    simpa only [hd,he,hl] using (fourth_link_construct v).1

#print axioms fourth_actual_incoming_iff
end Rec0Rotation.CompactRootFourthIncoming
