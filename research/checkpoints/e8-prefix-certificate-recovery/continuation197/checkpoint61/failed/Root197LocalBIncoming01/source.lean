import CompactRootThirdLayer
import Lean.PrivateName

/-! The global incoming-Link form of the accepted local B equations.
The next block's first coefficient is derived from the same original Link;
both binary words are the actual source carries. -/
namespace Rec0Rotation.CompactRootBranchOneIncoming
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "oneIncomingPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "oneIncomingExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))
macro "oneIncomingStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))
macro "oneIncomingProfileIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootThirdLayer
    `Rec0Rotation.CompactRootThirdLayer.profile_index))

private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega
private theorem next_index_zero (j : Block) :
    next80 (index j 0)=index j 1 := by apply Fin.ext; dsimp [next80,index]; omega
private theorem next_index_one (j : Block) :
    next80 (index j 1)=index j 2 := by apply Fin.ext; dsimp [next80,index]; omega
private theorem next_index_two (j : Block) :
    next80 (index j 2)=index j 3 := by apply Fin.ext; dsimp [next80,index]; omega
private theorem next_index_three (j : Block) :
    next80 (index j 3)=index (nextBlock j) 0 := by
  apply Fin.ext
  dsimp [next80,index,nextBlock]
  omega

private theorem profile_index (c d : Block → Bit) (j : Block) (r : Fin 4) :
    secondProfile c d (index j r) =
      match r.val with
      | 0 => ⟨0,1,9⟩ | 1 => ⟨1,0,0⟩
      | 2 => ⟨(d j).val,1,1+5*(c j).val-(d j).val⟩
      | _ => ⟨1,(c j).val,0⟩ := by
  exact oneIncomingProfileIndex c d j r

private theorem column_index (c : Block → Bit) (j : Block) (r : Fin 4) :
    secondColumn c (index j r) =
      match r.val with
      | 0 => 9 | 1 => 8 | 2 => 18 | _ => 9+5*(c j).val := by
  have hb : (⟨(4*j.val+r.val)/4,by omega⟩ : Block)=j := by
    apply Fin.ext
    change (4*j.val+r.val)/4=j.val
    omega
  unfold secondColumn
  rw [phase_index]
  change (match r.val with
    | 0 => 9 | 1 => 8 | 2 => 18
    | _ => 9+5*(c ⟨(4*j.val+r.val)/4,by omega⟩).val) = _
  rw [hb]

private theorem at_blocks (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty branchOneInner)) (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) ⟨0,1,8⟩ ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨0,1,0⟩ ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) ⟨1,0,8⟩ ∧
    Step 3 (p (index j 3)) (x (index j 3)) (x (index (nextBlock j) 0)) ⟨1,0,0⟩ := by
  have hs (i : Time80) := oneIncomingStep p branchOneInner x h i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero,branchOneInner,predecessorProfile] using
      (oneIncomingPhase _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,next_index_one,branchOneInner,predecessorProfile] using
      (oneIncomingPhase _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,next_index_two,branchOneInner,predecessorProfile] using
      (oneIncomingPhase _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,next_index_three,branchOneInner,predecessorProfile] using
      (oneIncomingPhase _ _ _ _ _).mp (hs (index j 3))

private theorem first_value (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨0,1,8⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨1,0,8⟩) : x0=9 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  omega

/-- A complete original incoming Link into B is exactly one of the accepted
second-profile/column families. No next-block value or free port is assumed. -/
theorem branch_one_incoming_iff (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty branchOneInner) ↔
      ∃ c d : Block → Bit, p=secondProfile c d ∧ x=secondColumn c := by
  constructor
  · intro h
    have hs (j : Block) := at_blocks p x h j
    have hx (j : Block) : x (index j 0)=9 :=
      first_value _ _ _ _ _ _ _ ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
    let c : Block → Bit := fun j =>
      ⟨(p (index j 3)).hi,by have hh := (hs j).2.2.2.1.2.1; omega⟩
    let d : Block → Bit := fun j =>
      ⟨(p (index j 2)).lo,by have hh := (hs j).2.2.1.1.1; omega⟩
    have hf (j : Block) :
        x (index j 0)=9 ∧ x (index j 1)=8 ∧ x (index j 2)=18 ∧
        x (index j 3)=9+5*(c j).val ∧
        p (index j 0)=⟨0,1,9⟩ ∧ p (index j 1)=⟨1,0,0⟩ ∧
        p (index j 2)=⟨(d j).val,1,1+5*(c j).val-(d j).val⟩ ∧
        p (index j 3)=⟨1,(c j).val,0⟩ := by
      obtain ⟨c0,d0,hh⟩ := (branch_one_four_steps_iff
        (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
        (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))).mp
          (by simpa only [hx (nextBlock j)] using hs j)
      have hc : c0=c j := by
        apply Fin.ext
        exact (congrArg Port.hi hh.2.2.2.2.2.2.2).symm
      have hd : d0=d j := by
        apply Fin.ext
        exact (congrArg Port.lo hh.2.2.2.2.2.2.1).symm
      simpa only [hc,hd] using hh
    refine ⟨c,d,?_,?_⟩
    · apply oneIncomingExt
      · intro j
        change p (index j 0)=secondProfile c d (index j 0)
        simpa only [profile_index] using (hf j).2.2.2.2.1
      · intro j
        change p (index j 1)=secondProfile c d (index j 1)
        simpa only [profile_index] using (hf j).2.2.2.2.2.1
      · intro j
        change p (index j 2)=secondProfile c d (index j 2)
        simpa only [profile_index] using (hf j).2.2.2.2.2.2.1
      · intro j
        change p (index j 3)=secondProfile c d (index j 3)
        simpa only [profile_index] using (hf j).2.2.2.2.2.2.2
    · apply oneIncomingExt
      · intro j
        change x (index j 0)=secondColumn c (index j 0)
        simpa only [column_index] using (hf j).1
      · intro j
        change x (index j 1)=secondColumn c (index j 1)
        simpa only [column_index] using (hf j).2.1
      · intro j
        change x (index j 2)=secondColumn c (index j 2)
        simpa only [column_index] using (hf j).2.2.1
      · intro j
        change x (index j 3)=secondColumn c (index j 3)
        simpa only [column_index] using (hf j).2.2.2.1
  · rintro ⟨c,d,rfl,rfl⟩
    exact (branch_one_two_links c d).1

#print axioms branch_one_incoming_iff
end Rec0Rotation.CompactRootBranchOneIncoming
