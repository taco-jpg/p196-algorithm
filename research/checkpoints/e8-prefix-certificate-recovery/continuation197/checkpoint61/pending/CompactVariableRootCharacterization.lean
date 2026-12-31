import CompactVariableRoot
import CompactRootPredecessor
import Lean.PrivateName

/-! Complete eighty-periodic predecessors of the variable root.
The actual phase-one high carries choose the word a. The existing scalar
iff then reads the SAME next block, including the cyclic temporal seam. -/
namespace Rec0Rotation.CompactVariableRootCharacterization
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactVariableRoot
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "variableIffBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactVariableRoot
    `Rec0Rotation.CompactVariableRoot.block))

macro "variableIffIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.index))

macro "variableIffPhaseIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.phase_index))

macro "variableIffBlockIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.block_index))

macro "variableIffNextZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_zero))

macro "variableIffNextOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_one))

macro "variableIffNextTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_two))

macro "variableIffNextThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_three))

macro "variableIffPhaseStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))

macro "variableIffLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))

macro "variableIffFourExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))

private abbrev blockAt (j : Block) (r : Fin 4) : Time80 :=
  variableIffIndex j r

private theorem at_blocks (f : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty (rootFamily f)))
    (j : Block) :
    Step 0 (p (blockAt j 0)) (x (blockAt j 0)) (x (blockAt j 1))
      ⟨(f j).val,0,(f j).val⟩ ∧
    Step 1 (p (blockAt j 1)) (x (blockAt j 1)) (x (blockAt j 2))
      ⟨0,1,0⟩ ∧
    Step 2 (p (blockAt j 2)) (x (blockAt j 2)) (x (blockAt j 3))
      ⟨1,0,9⟩ ∧
    Step 3 (p (blockAt j 3)) (x (blockAt j 3))
      (x (blockAt (nextBlock j) 0)) ⟨0,1,0⟩ := by
  have hs := variableIffLiftedStep p (rootFamily f) x h
  have hb (r : Fin 4) : variableIffBlock (variableIffIndex j r)=j :=
    variableIffBlockIndex j r
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [blockAt,variableIffPhaseIndex,variableIffNextZero,rootFamily,hb]
      using (variableIffPhaseStep _ _ _ _ _).mp (hs (variableIffIndex j 0))
  · simpa only [blockAt,variableIffPhaseIndex,variableIffNextOne,rootFamily,hb]
      using (variableIffPhaseStep _ _ _ _ _).mp (hs (variableIffIndex j 1))
  · simpa only [blockAt,variableIffPhaseIndex,variableIffNextTwo,rootFamily,hb]
      using (variableIffPhaseStep _ _ _ _ _).mp (hs (variableIffIndex j 2))
  · simpa only [blockAt,variableIffPhaseIndex,variableIffNextThree,rootFamily,hb]
      using (variableIffPhaseStep _ _ _ _ _).mp (hs (variableIffIndex j 3))

private theorem actual_start (f : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨f.val,0,f.val⟩)
    (h1 : Step 1 p1 x1 x2 ⟨0,1,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨1,0,9⟩) :
    p1.hi ≤ 1 ∧ x1=4+5*p1.hi ∧ x0=4+5*p1.hi+9*f.val := by
  rcases p0 with ⟨l0,r0,d0⟩
  rcases p1 with ⟨l1,r1,d1⟩
  rcases p2 with ⟨l2,r2,d2⟩
  have hf := f.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1 h2
  have hx2 : x2=9 := by omega
  have hr1 : r1=0 ∨ r1=1 := by omega
  have hx1 : x1=4 ∨ x1=9 := by
    rcases hr1 with hr1|hr1 <;> omega
  have hfb : f.val=0 ∨ f.val=1 := by omega
  change r1 ≤ 1 ∧ x1=4+5*r1 ∧ x0=4+5*r1+9*f.val
  refine ⟨by omega,?_,?_⟩
  · rcases hx1 with hx1|hx1 <;> omega
  · rcases hx1 with hx1|hx1 <;> rcases hfb with hfb|hfb <;> omega

/-- Every original Link into an eighty-periodic variable root is exactly
one of the existing admissible predecessor profiles and columns.
No next-block value is assumed independently of the given column. -/
theorem variable_root_predecessor_eighty_iff
    (f : Block → Bit) (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty (rootFamily f)) ↔
      ∃ a b e : Block → Bit,
        (∀ j, Admissible (f j) (a j) (e j)) ∧
        p = outerProfile f a b e ∧ x = outerColumn f a b := by
  classical
  constructor
  · intro h
    have hs := at_blocks f p x h
    have hv (j : Block) :
        (p (blockAt j 1)).hi ≤ 1 ∧
        x (blockAt j 1)=4+5*(p (blockAt j 1)).hi ∧
        x (blockAt j 0)=4+5*(p (blockAt j 1)).hi+9*(f j).val :=
      actual_start (f j) (p (blockAt j 0)) (p (blockAt j 1))
        (p (blockAt j 2)) (x (blockAt j 0)) (x (blockAt j 1))
        (x (blockAt j 2)) (x (blockAt j 3))
        (hs j).1 (hs j).2.1 (hs j).2.2.1
    let a : Block → Bit := fun j =>
      ⟨(p (blockAt j 1)).hi,by have hh := (hv j).1; omega⟩
    have hstart (j : Block) :
        x (blockAt j 0)=4+5*(a j).val+9*(f j).val :=
      (hv j).2.2
    have hlocal (j : Block) : ∃ bj ej : Bit,
        Admissible (f j) (a j) ej ∧
        x (blockAt j 0)=4+5*(a j).val+9*(f j).val ∧
        x (blockAt j 1)=4+5*(a j).val ∧
        x (blockAt j 2)=9 ∧
        x (blockAt j 3)=tailCoefficient (f (nextBlock j)) (a (nextBlock j)) bj ∧
        p (blockAt j 0)=⟨ej.val,(f j).val,4+5*(a j).val-(f j).val+ej.val⟩ ∧
        p (blockAt j 1)=⟨0,(a j).val,0⟩ ∧
        p (blockAt j 2)=⟨1,0,tailCoefficient (f (nextBlock j)) (a (nextBlock j)) bj⟩ ∧
        p (blockAt j 3)=⟨CompactVariableRoot.tailLow (f (nextBlock j)) (a (nextBlock j)),
          CompactVariableRoot.tailHigh (f (nextBlock j)) (a (nextBlock j)) bj,0⟩ := by
      have hh := (variable_root_four_steps_iff
        (f j) (f (nextBlock j)) (a (nextBlock j))
        (p (blockAt j 0)) (p (blockAt j 1)) (p (blockAt j 2)) (p (blockAt j 3))
        (x (blockAt j 0)) (x (blockAt j 1)) (x (blockAt j 2)) (x (blockAt j 3))
        (x (blockAt (nextBlock j) 0)) (hstart (nextBlock j))).mp (hs j)
      rcases hh with ⟨aj,bj,ej,had,hx0,hx1,hx2,hx3,hp0,hp1,hp2,hp3⟩
      have ha : aj=a j := by
        apply Fin.ext
        have hh := congrArg Port.hi hp1
        change (p (blockAt j 1)).hi=aj.val at hh
        exact hh.symm
      subst aj
      exact ⟨bj,ej,had,hx0,hx1,hx2,hx3,hp0,hp1,hp2,hp3⟩
    let b : Block → Bit := fun j => Classical.choose (hlocal j)
    let e : Block → Bit := fun j => Classical.choose (Classical.choose_spec (hlocal j))
    have hd := fun j => Classical.choose_spec (Classical.choose_spec (hlocal j))
    have hb (j : Block) (r : Fin 4) :
        variableIffBlock (variableIffIndex j r)=j := variableIffBlockIndex j r
    refine ⟨a,b,e,?_,?_,?_⟩
    · intro j
      exact (hd j).1
    · apply variableIffFourExt
      · intro j
        rcases hd j with ⟨_,_,_,_,_,hp0,_,_,_⟩
        simpa only [blockAt,outerProfile,variableIffPhaseIndex,hb] using hp0
      · intro j
        rcases hd j with ⟨_,_,_,_,_,_,hp1,_,_⟩
        simpa only [blockAt,outerProfile,variableIffPhaseIndex,hb] using hp1
      · intro j
        rcases hd j with ⟨_,_,_,_,_,_,_,hp2,_⟩
        simpa only [blockAt,outerProfile,variableIffPhaseIndex,hb] using hp2
      · intro j
        rcases hd j with ⟨_,_,_,_,_,_,_,_,hp3⟩
        simpa only [blockAt,outerProfile,variableIffPhaseIndex,hb] using hp3
    · apply variableIffFourExt
      · intro j
        rcases hd j with ⟨_,hx0,_,_,_,_,_,_,_⟩
        simpa only [blockAt,outerColumn,variableIffPhaseIndex,hb] using hx0
      · intro j
        rcases hd j with ⟨_,_,hx1,_,_,_,_,_,_⟩
        simpa only [blockAt,outerColumn,variableIffPhaseIndex,hb] using hx1
      · intro j
        rcases hd j with ⟨_,_,_,hx2,_,_,_,_,_,_⟩
        simpa only [blockAt,outerColumn,variableIffPhaseIndex,hb] using hx2
      · intro j
        rcases hd j with ⟨_,_,_,_,hx3,_,_,_,_,_⟩
        simpa only [blockAt,outerColumn,variableIffPhaseIndex,hb] using hx3
  · rintro ⟨a,b,e,he,rfl,rfl⟩
    exact (variable_root_predecessor_construct f a b e he).1

#print axioms variable_root_predecessor_eighty_iff
end Rec0Rotation.CompactVariableRootCharacterization
