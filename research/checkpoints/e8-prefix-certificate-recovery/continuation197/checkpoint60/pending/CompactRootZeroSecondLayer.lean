import CompactRootZeroLayer
import Lean.PrivateName

/-! The next exact original incoming column in the zero branch.
Both free words are actual source-carry parameters. The final phase
uses the next cyclic block; no further incoming Link is assumed. -/
namespace Rec0Rotation.CompactRootZeroSecondLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "zeroLayerPhaseStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.phase_step))
macro "zeroLayerLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.lifted_step))
macro "zeroLayerFourExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.four_ext))

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

def ZeroSecondCompatible (e a b : Block → Bit) : Prop :=
  ∀ j, (e j).val ≤ (a j).val ∧ (b j).val ≤ (e (nextBlock j)).val

def zeroSecondColumn (e b : Block → Bit) (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 9*(e (block i)).val
  | 1 => 4
  | 2 => 9
  | _ => 10-(e (nextBlock (block i))).val+5*(b (block i)).val

def zeroSecondProfile (e a b : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨(a (block i)).val,(e (block i)).val,
      (a (block i)).val-(e (block i)).val⟩
  | 1 => ⟨1,0,0⟩
  | 2 => ⟨0,1,1-(e (nextBlock (block i))).val+5*(b (block i)).val⟩
  | _ => ⟨(e (nextBlock (block i))).val,
      1-(e (nextBlock (block i))).val+(b (block i)).val,0⟩

private theorem scalar_steps (e E a b : Bit)
    (hea : e.val ≤ a.val) (hbE : b.val ≤ E.val) :
    Step 0 ⟨a.val,e.val,a.val-e.val⟩ (9*e.val) 4 ⟨e.val,1,3+e.val⟩ ∧
    Step 1 ⟨1,0,0⟩ 4 9 ⟨0,0,0⟩ ∧
    Step 2 ⟨0,1,1-E.val+5*b.val⟩ 9 (10-E.val+5*b.val) ⟨0,1,0⟩ ∧
    Step 3 ⟨E.val,1-E.val+b.val,0⟩ (10-E.val+5*b.val) (9*E.val)
      ⟨1,0,0⟩ := by
  have he := e.isLt
  have hE := E.isLt
  have ha := a.isLt
  have hb := b.isLt
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  dsimp only
  omega

private theorem first_three_force_start (e : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨e.val,1,3+e.val⟩)
    (h1 : Step 1 p1 x1 x2 ⟨0,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨0,1,0⟩) :
    x0=9*e.val := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  have he := e.isLt
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1 h2
  dsimp only at h0 h1 h2
  omega

/-- Exact four-step scalar classification with the next actual phase-zero
value9*E. The two parameters encode the source low and high carries. -/
theorem zero_second_four_steps_iff (e E : Bit) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨e.val,1,3+e.val⟩ ∧
      Step 1 p1 x1 x2 ⟨0,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨0,1,0⟩ ∧
      Step 3 p3 x3 (9*E.val) ⟨1,0,0⟩) ↔
    ∃ a b : Bit, e.val ≤ a.val ∧ b.val ≤ E.val ∧
      x0=9*e.val ∧ x1=4 ∧ x2=9 ∧ x3=10-E.val+5*b.val ∧
      p0=⟨a.val,e.val,a.val-e.val⟩ ∧ p1=⟨1,0,0⟩ ∧
      p2=⟨0,1,1-E.val+5*b.val⟩ ∧ p3=⟨E.val,1-E.val+b.val,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    have he := e.isLt
    have hE := E.isLt
    simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    dsimp only at hs
    refine ⟨⟨l0,by omega⟩,⟨h3+E.val-1,by omega⟩,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (congr 1 <;> omega)
  · rintro ⟨a,b,hea,hbE,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact scalar_steps e E a b hea hbE

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega

private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := by
  apply Fin.ext
  dsimp [block,index]
  omega

private theorem outer_profile_index (e : Block → Bit) (j : Block) (r : Fin 4) :
    zeroOuterProfile e (index j r) =
      match r.val with
      | 0 => ⟨(e j).val,1,3+(e j).val⟩
      | 1 => ⟨0,0,0⟩
      | 2 => ⟨0,1,0⟩
      | _ => ⟨1,0,0⟩ := by
  unfold zeroOuterProfile
  rw [phase_index]
  change (match r.val with
      | 0 => (⟨(e (block (index j r))).val,1,3+(e (block (index j r))).val⟩ : Port)
      | 1 => ⟨0,0,0⟩
      | 2 => ⟨0,1,0⟩
      | _ => ⟨1,0,0⟩) = _
  rw [block_index]

private theorem next_index_zero (j : Block) :
    next80 (index j 0)=index j 1 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_one (j : Block) :
    next80 (index j 1)=index j 2 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_two (j : Block) :
    next80 (index j 2)=index j 3 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_three (j : Block) :
    next80 (index j 3)=index (nextBlock j) 0 := by
  apply Fin.ext
  dsimp [next80,index,nextBlock]
  omega

private theorem at_blocks (e : Block → Bit) (p : Time80 → Port) (x : Time80 → Nat)
    (h : ∀ i, Step i.val (p i) (x i) (x (next80 i)) (zeroOuterProfile e i))
    (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1))
      ⟨(e j).val,1,3+(e j).val⟩ ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨0,0,0⟩ ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) ⟨0,1,0⟩ ∧
    Step 3 (p (index j 3)) (x (index j 3))
      (x (index (nextBlock j) 0)) ⟨1,0,0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,outer_profile_index,next_index_zero] using
      (zeroLayerPhaseStep _ _ _ _ _).mp (h (index j 0))
  · simpa only [phase_index,outer_profile_index,next_index_one] using
      (zeroLayerPhaseStep _ _ _ _ _).mp (h (index j 1))
  · simpa only [phase_index,outer_profile_index,next_index_two] using
      (zeroLayerPhaseStep _ _ _ _ _).mp (h (index j 2))
  · simpa only [phase_index,outer_profile_index,next_index_three] using
      (zeroLayerPhaseStep _ _ _ _ _).mp (h (index j 3))

private theorem all_steps (e a b : Block → Bit) (hc : ZeroSecondCompatible e a b) :
    ∀ i, Step i.val (zeroSecondProfile e a b i) (zeroSecondColumn e b i)
      (zeroSecondColumn e b (next80 i)) (zeroOuterProfile e i) := by
  intro i
  have hs := scalar_steps (e (block i)) (e (nextBlock (block i)))
    (a (block i)) (b (block i)) (hc (block i)).1 (hc (block i)).2
  have hr : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (zeroLayerPhaseStep _ _ _ _ _).mpr
  rcases hr with hr|hr|hr|hr
  · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
    simpa only [zeroSecondProfile,zeroSecondColumn,zeroOuterProfile,hr,hn] using hs.1
  · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
    simpa only [zeroSecondProfile,zeroSecondColumn,zeroOuterProfile,hr,hn] using hs.2.1
  · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
    have hb : block (next80 i)=block i := by
      apply Fin.ext
      dsimp [block,next80]
      omega
    simpa only [zeroSecondProfile,zeroSecondColumn,zeroOuterProfile,hr,hn,hb]
      using hs.2.2.1
  · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
    have hb : block (next80 i)=nextBlock (block i) := by
      apply Fin.ext
      dsimp [block,next80,nextBlock]
      omega
    simpa only [zeroSecondProfile,zeroSecondColumn,zeroOuterProfile,hr,hn,hb]
      using hs.2.2.2

private theorem incoming_link (e a b : Block → Bit) (hc : ZeroSecondCompatible e a b) :
    Link (liftEighty (zeroSecondProfile e a b)) (liftEighty (zeroSecondColumn e b))
      (liftEighty (zeroOuterProfile e)) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have h := all_steps e a b hc j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht]
    using h

/-- Complete original-Link parametrization. Both binary source words are
recovered from the same actual profile, with the cyclic successor retained. -/
theorem zero_second_incoming_iff (e : Block → Bit) (p : Time80 → Port)
    (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty (zeroOuterProfile e)) ↔
      ∃ a b : Block → Bit, ZeroSecondCompatible e a b ∧
        p=zeroSecondProfile e a b ∧ x=zeroSecondColumn e b := by
  constructor
  · intro h
    have h80 : ∀ i, Step i.val (p i) (x i) (x (next80 i)) (zeroOuterProfile e i) :=
      zeroLayerLiftedStep p (zeroOuterProfile e) x h
    have hs (j : Block) := at_blocks e p x h80 j
    have hstart (j : Block) : x (index j 0)=9*(e j).val :=
      first_three_force_start (e j) _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
    let a : Block → Bit := fun j =>
      ⟨(p (index j 0)).lo,by have hj := (h80 (index j 0)).1.1; omega⟩
    let b : Block → Bit := fun j =>
      ⟨(p (index j 3)).hi+(e (nextBlock j)).val-1,by
        have hj := (h80 (index j 3)).1.2.1
        have hn := (e (nextBlock j)).isLt
        omega⟩
    have hf (j : Block) :
        ((e j).val ≤ (a j).val ∧ (b j).val ≤ (e (nextBlock j)).val) ∧
        (p (index j 0)=⟨(a j).val,(e j).val,(a j).val-(e j).val⟩ ∧
         p (index j 1)=⟨1,0,0⟩ ∧
         p (index j 2)=⟨0,1,1-(e (nextBlock j)).val+5*(b j).val⟩ ∧
         p (index j 3)=⟨(e (nextBlock j)).val,1-(e (nextBlock j)).val+(b j).val,0⟩) ∧
        (x (index j 0)=9*(e j).val ∧ x (index j 1)=4 ∧
         x (index j 2)=9 ∧ x (index j 3)=10-(e (nextBlock j)).val+5*(b j).val) := by
      have h3 : Step 3 (p (index j 3)) (x (index j 3))
          (9*(e (nextBlock j)).val) ⟨1,0,0⟩ := by
        simpa only [hstart (nextBlock j)] using (hs j).2.2.2
      obtain ⟨u,v,heu,hvE,hx0,hx1,hx2,hx3,hp0,hp1,hp2,hp3⟩ :=
        (zero_second_four_steps_iff (e j) (e (nextBlock j)) _ _ _ _ _ _ _ _).mp
          ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1,h3⟩
      have hu : u=a j := by
        apply Fin.ext
        change u.val=(p (index j 0)).lo
        have hh := congrArg Port.lo hp0
        exact hh.symm
      have hv : v=b j := by
        apply Fin.ext
        change v.val=(p (index j 3)).hi+(e (nextBlock j)).val-1
        have hh := congrArg Port.hi hp3
        have hn := (e (nextBlock j)).isLt
        dsimp only at hh
        omega
      subst u
      subst v
      exact ⟨⟨heu,hvE⟩,⟨hp0,hp1,hp2,hp3⟩,⟨hx0,hx1,hx2,hx3⟩⟩
    refine ⟨a,b,fun j => (hf j).1,?_,?_⟩
    · apply zeroLayerFourExt
      · intro j
        change p (index j 0)=zeroSecondProfile e a b (index j 0)
        simpa only [zeroSecondProfile,phase_index,block_index] using (hf j).2.1.1
      · intro j
        change p (index j 1)=zeroSecondProfile e a b (index j 1)
        simpa only [zeroSecondProfile,phase_index,block_index] using (hf j).2.1.2.1
      · intro j
        change p (index j 2)=zeroSecondProfile e a b (index j 2)
        simpa only [zeroSecondProfile,phase_index,block_index] using (hf j).2.1.2.2.1
      · intro j
        change p (index j 3)=zeroSecondProfile e a b (index j 3)
        simpa only [zeroSecondProfile,phase_index,block_index] using (hf j).2.1.2.2.2
    · apply zeroLayerFourExt
      · intro j
        change x (index j 0)=zeroSecondColumn e b (index j 0)
        simpa only [zeroSecondColumn,phase_index,block_index] using (hf j).2.2.1
      · intro j
        change x (index j 1)=zeroSecondColumn e b (index j 1)
        simpa only [zeroSecondColumn,phase_index,block_index] using (hf j).2.2.2.1
      · intro j
        change x (index j 2)=zeroSecondColumn e b (index j 2)
        simpa only [zeroSecondColumn,phase_index,block_index] using (hf j).2.2.2.2.1
      · intro j
        change x (index j 3)=zeroSecondColumn e b (index j 3)
        simpa only [zeroSecondColumn,phase_index,block_index] using (hf j).2.2.2.2.2
  · rintro ⟨a,b,hc,rfl,rfl⟩
    exact incoming_link e a b hc

/-- Every cyclic e word has this one more original incoming column.
This does not assert a further extension or a donor-compatible boundary. -/
theorem zero_second_every_word (e : Block → Bit) :
    Link (liftEighty (zeroSecondProfile e e (fun _ => 0)))
      (liftEighty (zeroSecondColumn e (fun _ => 0)))
      (liftEighty (zeroOuterProfile e)) := by
  apply incoming_link
  intro j
  exact ⟨Nat.le_refl _,Nat.zero_le _⟩

/-- The new constructive Link joins the two existing original Links into
the fixed root. The original inverse reconstructs the same new column. -/
theorem zero_second_three_links (e a b : Block → Bit)
    (hc : ZeroSecondCompatible e a b) :
    Link (liftEighty (zeroSecondProfile e a b)) (liftEighty (zeroSecondColumn e b))
      (liftEighty (zeroOuterProfile e)) ∧
    Link (liftEighty (zeroOuterProfile e)) (liftEighty zeroOuterColumn)
      (liftEighty branchZeroInner) ∧
    Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (zeroSecondProfile e a b)) (liftEighty (zeroOuterProfile e)) =
      liftEighty (zeroSecondColumn e b) := by
  have hn := incoming_link e a b hc
  have hi := branch_zero_two_links e
  exact ⟨hn,hi.1,hi.2.1,rebuild_eq _ _ _ hn⟩

#print axioms zero_second_four_steps_iff
#print axioms zero_second_incoming_iff
#print axioms zero_second_every_word
#print axioms zero_second_three_links
end Rec0Rotation.CompactRootZeroSecondLayer
