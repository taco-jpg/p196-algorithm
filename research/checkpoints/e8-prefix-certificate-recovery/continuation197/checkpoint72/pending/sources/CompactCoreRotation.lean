import CompactCapRotation
import CompactRootCapObstruction

/-! Rotation of the six original Core families and their same-path obstruction.
The block word is reindexed without any constancy assumption. -/
namespace Rec0Rotation.CompactCoreRotation
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootCapObstruction
open Rec0Rotation.CompactCapRotation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

private def blockAt (i : Time80) : Block := ⟨i.val/4,by omega⟩

/-- Reindex the binary block word for a rotation by a multiple of four. -/
def rotateBlockWord (r : Nat) (f : Block → Bit) (j : Block) : Bit :=
  f ⟨(j.val+r/4)%20,by omega⟩

private theorem rotated_phase (r : Nat) (hr : r%4=0) (i : Time80) :
    ((i.val+r)%80)%4=i.val%4 := by
  omega

private theorem rotated_block (r : Nat) (hr : r%4=0) (i : Time80) :
    blockAt ⟨(i.val+r)%80,by omega⟩ =
      (⟨((blockAt i).val+r/4)%20,by omega⟩ : Block) := by
  apply Fin.ext
  change ((i.val+r)%80)/4=(i.val/4+r/4)%20
  omega

private theorem rotate_phase_family (r : Nat) (hr : r%4=0)
    (F : Nat → Port) :
    rotate80 r (fun i => F (i.val%4)) = (fun i => F (i.val%4)) := by
  funext i
  change F (((i.val+r)%80)%4)=F (i.val%4)
  rw [rotated_phase r hr i]

private theorem rotate_word_family (r : Nat) (hr : r%4=0)
    (F : Nat → Bit → Port) (f : Block → Bit) :
    rotate80 r (fun i => F (i.val%4) (f (blockAt i))) =
      (fun i => F (i.val%4) (rotateBlockWord r f (blockAt i))) := by
  funext i
  change F (((i.val+r)%80)%4) (f (blockAt ⟨(i.val+r)%80,by omega⟩)) =
    F (i.val%4) (f ⟨((blockAt i).val+r/4)%20,by omega⟩)
  rw [rotated_phase r hr i,rotated_block r hr i]

private theorem rotate_root (r : Nat) (hr : r%4=0) (f : Block → Bit) :
    rotate80 r (CompactVariableRoot.rootFamily f) =
      CompactVariableRoot.rootFamily (rotateBlockWord r f) := by
  exact rotate_word_family r hr
    (fun z b => match z with
      | 0 => ⟨b.val,0,b.val⟩
      | 1 => ⟨0,1,0⟩
      | 2 => ⟨1,0,9⟩
      | _ => ⟨0,1,0⟩) f

private theorem rotate_branch_zero (r : Nat) (hr : r%4=0) :
    rotate80 r CompactRootZeroLayer.branchZeroInner =
      CompactRootZeroLayer.branchZeroInner := by
  exact rotate_phase_family r hr
    (fun z => match z with
      | 0 => ⟨1,1,4⟩
      | 1 => ⟨0,0,0⟩
      | 2 => ⟨1,0,6⟩
      | _ => ⟨0,0,0⟩)

private theorem rotate_branch_one (r : Nat) (hr : r%4=0) :
    rotate80 r CompactRootSecondLayer.branchOneInner =
      CompactRootSecondLayer.branchOneInner := by
  exact rotate_phase_family r hr
    (fun z => match z with
      | 0 => ⟨0,1,8⟩
      | 1 => ⟨0,1,0⟩
      | 2 => ⟨1,0,8⟩
      | _ => ⟨1,0,0⟩)

private theorem rotate_fourth (r : Nat) (hr : r%4=0) (v : Block → Bit) :
    rotate80 r (CompactRootOneThirdLayer.fourthProfile v) =
      CompactRootOneThirdLayer.fourthProfile (rotateBlockWord r v) := by
  exact rotate_word_family r hr
    (fun z b => match z with
      | 0 => ⟨1,0,0⟩
      | 1 => ⟨0,1,0⟩
      | 2 => ⟨b.val,0,9-b.val⟩
      | _ => ⟨0,1,0⟩) v

private theorem rotate_turn (r : Nat) (hr : r%4=0) (f : Block → Bit) :
    rotate80 r (CompactRootOneFourthLayer.turnProfile f) =
      CompactRootOneFourthLayer.turnProfile (rotateBlockWord r f) := by
  exact rotate_word_family r hr
    (fun z b => match z with
      | 0 => ⟨b.val,1,8+b.val⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨0,1,0⟩
      | _ => ⟨1,0,0⟩) f

private theorem rotate_merge (r : Nat) (hr : r%4=0) :
    rotate80 r CompactRootTurnMerge.mergeProfile =
      CompactRootTurnMerge.mergeProfile := by
  exact rotate_phase_family r hr
    (fun z => match z with
      | 0 => ⟨1,0,1⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨0,1,1⟩
      | _ => ⟨0,1,0⟩)

/-- Every Core family remains a Core after a phase-preserving rotation. -/
theorem core_rotate80 (r : Nat) (hr : r%4=0) (p : Time80 → Port)
    (hc : Core p) : Core (rotate80 r p) := by
  cases hc with
  | root f =>
      rw [rotate_root r hr f]
      exact Core.root (rotateBlockWord r f)
  | branchZero =>
      rw [rotate_branch_zero r hr]
      exact Core.branchZero
  | branchOne =>
      rw [rotate_branch_one r hr]
      exact Core.branchOne
  | fourth v =>
      rw [rotate_fourth r hr v]
      exact Core.fourth (rotateBlockWord r v)
  | turn f =>
      rw [rotate_turn r hr f]
      exact Core.turn (rotateBlockWord r f)
  | merge =>
      rw [rotate_merge r hr]
      exact Core.merge

/-- Rotate every supplied profile and column in the same finite Path. -/
theorem path_rotate80 (r : Nat) (hr : r%4=0) (n : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hp : Path n P X) :
    Path n (fun i => rotate80 r (P i)) (fun i => rotate80 r (X i)) := by
  intro i hi
  exact rotate80_link r hr (P (i+1)) (P i) (X i) (hp i hi)

private theorem liftEighty_injective (p q : Time80 → Port)
    (h : liftEighty p=liftEighty q) : p=q := by
  funext i
  have hi : i.val<240 := by have h80 := i.isLt; omega
  have hh := congrFun h (⟨i.val,hi⟩ : Time)
  simpa only [liftEighty,Nat.mod_eq_of_lt i.isLt] using hh

/-- A finite same-path chain from any Core cannot end at any original donor cut.
The inverse shift is the original (80-(44*u mod 80)) mod 80. -/
theorem no_finite_core_to_cut_donor_path
    (u : Fin 20) (n : Nat) (P : Nat → Time80 → Port)
    (X : Nat → Time80 → Nat) (hc : Core (P 0)) (hp : Path n P X) :
    liftEighty (P n) ≠
      liftEighty (fun t : Time80 => donorPort u.val t.val) := by
  let r := (80-CompactCutRotation.cutShift u)%80
  have hr : r%4=0 := inverse_cut_phase u
  have hs := all_core_safe n (rotate80 r (P 0)) (core_rotate80 r hr (P 0) hc)
  have hn := hs (fun i => rotate80 r (P i)) (fun i => rotate80 r (X i))
    rfl (path_rotate80 r hr n P X hp)
  intro he
  have heq : P n=(fun t : Time80 => donorPort u.val t.val) :=
    liftEighty_injective (P n) (fun t : Time80 => donorPort u.val t.val) he
  apply hn
  change liftEighty (rotate80 r (P n)) = zeroDonorProfile
  rw [heq]
  exact rotate80_donor_inverse u

#print axioms core_rotate80
#print axioms path_rotate80
#print axioms no_finite_core_to_cut_donor_path
end Rec0Rotation.CompactCoreRotation
