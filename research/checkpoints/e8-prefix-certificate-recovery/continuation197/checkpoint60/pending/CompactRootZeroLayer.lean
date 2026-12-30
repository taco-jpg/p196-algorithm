import CompactRootPredecessor

/-! Exact incoming columns for the a=0 immediate-root branch.
The free word records the actual phase-zero low carry. No donor, further
incoming column, or indefinitely extendible boundary is assumed. -/
namespace Rec0Rotation.CompactRootZeroLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

def branchZeroInner : Time80 → Port :=
  predecessorProfile (fun _ => 0) (fun _ => 1)

def branchZeroInnerColumn : Time80 → Nat :=
  predecessorColumn (fun _ => 0)

def zeroOuterColumn (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 13
  | 1 => 8
  | 2 => 16
  | _ => 6

def zeroOuterProfile (e : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨(e (block i)).val,1,3+(e (block i)).val⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨0,1,0⟩
  | _ => ⟨1,0,0⟩

private theorem scalar_steps (e : Bit) :
    Step 0 ⟨e.val,1,3+e.val⟩ 13 8 ⟨1,1,4⟩ ∧
    Step 1 ⟨0,0,0⟩ 8 16 ⟨0,0,0⟩ ∧
    Step 2 ⟨0,1,0⟩ 16 6 ⟨1,0,6⟩ ∧
    Step 3 ⟨1,0,0⟩ 6 13 ⟨0,0,0⟩ := by
  have he := e.isLt
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  dsimp only
  omega

private theorem first_three_force_start (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨1,1,4⟩)
    (h1 : Step 1 p1 x1 x2 ⟨0,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨1,0,6⟩) :
    x0=13 := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1 h2
  dsimp only at h0 h1 h2
  omega

/-- Four exact original steps, with the next actual phase-zero value13.
Only the phase-zero low carry remains free. -/
theorem branch_zero_four_steps_iff (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨1,1,4⟩ ∧
      Step 1 p1 x1 x2 ⟨0,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,0,6⟩ ∧
      Step 3 p3 x3 13 ⟨0,0,0⟩) ↔
    ∃ e : Bit,
      x0=13 ∧ x1=8 ∧ x2=16 ∧ x3=6 ∧
      p0=⟨e.val,1,3+e.val⟩ ∧ p1=⟨0,0,0⟩ ∧
      p2=⟨0,1,0⟩ ∧ p3=⟨1,0,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    dsimp only at hs
    refine ⟨⟨l0,by omega⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (congr 1 <;> omega)
  · rintro ⟨e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact scalar_steps e

private theorem phase_step (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2=t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega

private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := by
  apply Fin.ext
  dsimp [block,index]
  omega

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

private theorem lifted_step (p q : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty q)) (i : Time80) :
    Step i.val (p i) (x i) (x (next80 i)) (q i) := by
  have hi : i.val<240 := by have := i.isLt; omega
  have hh := h ⟨i.val,hi⟩
  have hm : i.val%80=i.val := Nat.mod_eq_of_lt i.isLt
  have ht : ((i.val+1)%240)%80=(i.val+1)%80 := by omega
  simpa only [liftEighty,tick,next80,hm,ht] using hh

private theorem at_blocks (p : Time80 → Port) (x : Time80 → Nat)
    (h : ∀ i, Step i.val (p i) (x i) (x (next80 i)) (branchZeroInner i))
    (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) ⟨1,1,4⟩ ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨0,0,0⟩ ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) ⟨1,0,6⟩ ∧
    Step 3 (p (index j 3)) (x (index j 3))
      (x (index (nextBlock j) 0)) ⟨0,0,0⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero,branchZeroInner,predecessorProfile] using
      (phase_step _ _ _ _ _).mp (h (index j 0))
  · simpa only [phase_index,next_index_one,branchZeroInner,predecessorProfile] using
      (phase_step _ _ _ _ _).mp (h (index j 1))
  · simpa only [phase_index,next_index_two,branchZeroInner,predecessorProfile] using
      (phase_step _ _ _ _ _).mp (h (index j 2))
  · simpa only [phase_index,next_index_three,branchZeroInner,predecessorProfile] using
      (phase_step _ _ _ _ _).mp (h (index j 3))
private theorem four_ext {α : Type} (f g : Time80 → α)
    (h0 : ∀ j, f (index j 0) = g (index j 0))
    (h1 : ∀ j, f (index j 1) = g (index j 1))
    (h2 : ∀ j, f (index j 2) = g (index j 2))
    (h3 : ∀ j, f (index j 3) = g (index j 3)) : f = g := by
  funext i
  let j := block i
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  · have hi : i = index j 0 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    exact h0 j
  · have hi : i = index j 1 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    exact h1 j
  · have hi : i = index j 2 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    exact h2 j
  · have hi : i = index j 3 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    exact h3 j

private theorem all_steps (e : Block → Bit) :
    ∀ i, Step i.val (zeroOuterProfile e i) (zeroOuterColumn i)
      (zeroOuterColumn (next80 i)) (branchZeroInner i) := by
  intro i
  have hs := scalar_steps (e (block i))
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (phase_step _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc
  · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
    simpa only [zeroOuterProfile,zeroOuterColumn,branchZeroInner,predecessorProfile,hc,hn]
      using hs.1
  · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
    simpa only [zeroOuterProfile,zeroOuterColumn,branchZeroInner,predecessorProfile,hc,hn]
      using hs.2.1
  · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
    simpa only [zeroOuterProfile,zeroOuterColumn,branchZeroInner,predecessorProfile,hc,hn]
      using hs.2.2.1
  · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
    simpa only [zeroOuterProfile,zeroOuterColumn,branchZeroInner,predecessorProfile,hc,hn]
      using hs.2.2.2

private theorem outer_link (e : Block → Bit) :
    Link (liftEighty (zeroOuterProfile e)) (liftEighty (zeroOuterColumn))
      (liftEighty branchZeroInner) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have h := all_steps e j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht]
    using h


/-- Complete parametrization of actual period80 incoming columns for the
zero branch. The phase-zero carry word is recovered from the same profile. -/
theorem branch_zero_incoming_iff (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty branchZeroInner) ↔
      ∃ e : Block → Bit, p=zeroOuterProfile e ∧ x=zeroOuterColumn := by
  constructor
  · intro h
    have h80 := lifted_step p branchZeroInner x h
    have hs (j : Block) := at_blocks p x h80 j
    have hstart (j : Block) : x (index j 0)=13 :=
      first_three_force_start _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
    let e : Block → Bit := fun j =>
      ⟨(p (index j 0)).lo,by have hj := (h80 (index j 0)).1.1; omega⟩
    have hf (j : Block) :
        p (index j 0)=⟨(e j).val,1,3+(e j).val⟩ ∧
        p (index j 1)=⟨0,0,0⟩ ∧
        p (index j 2)=⟨0,1,0⟩ ∧
        p (index j 3)=⟨1,0,0⟩ ∧
        x (index j 0)=13 ∧ x (index j 1)=8 ∧
        x (index j 2)=16 ∧ x (index j 3)=6 := by
      have h3 : Step 3 (p (index j 3)) (x (index j 3)) 13 ⟨0,0,0⟩ := by
        simpa only [hstart (nextBlock j)] using (hs j).2.2.2
      obtain ⟨b,hx0,hx1,hx2,hx3,hp0,hp1,hp2,hp3⟩ :=
        (branch_zero_four_steps_iff _ _ _ _ _ _ _ _).mp
          ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1,h3⟩
      have hb : b=e j := by
        apply Fin.ext
        change b.val=(p (index j 0)).lo
        have he := congrArg Port.lo hp0
        exact he.symm
      subst b
      exact ⟨hp0,hp1,hp2,hp3,hx0,hx1,hx2,hx3⟩
    refine ⟨e,?_,?_⟩
    · apply four_ext
      · intro j
        simpa only [zeroOuterProfile,phase_index,block_index] using (hf j).1
      · intro j
        simpa only [zeroOuterProfile,phase_index,block_index] using (hf j).2.1
      · intro j
        simpa only [zeroOuterProfile,phase_index,block_index] using (hf j).2.2.1
      · intro j
        simpa only [zeroOuterProfile,phase_index,block_index] using (hf j).2.2.2.1
    · apply four_ext
      · intro j
        simpa only [zeroOuterColumn,phase_index] using (hf j).2.2.2.2.1
      · intro j
        simpa only [zeroOuterColumn,phase_index] using (hf j).2.2.2.2.2.1
      · intro j
        simpa only [zeroOuterColumn,phase_index] using (hf j).2.2.2.2.2.2.1
      · intro j
        simpa only [zeroOuterColumn,phase_index] using (hf j).2.2.2.2.2.2.2
  · rintro ⟨e,rfl,rfl⟩
    exact outer_link e

/-- Every binary carry word gives the two original Links into the fixed
root. The existing inverse reconstructs this exact outer column. -/
theorem branch_zero_two_links (e : Block → Bit) :
    Link (liftEighty (zeroOuterProfile e)) (liftEighty zeroOuterColumn)
      (liftEighty branchZeroInner) ∧
    Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (zeroOuterProfile e)) (liftEighty branchZeroInner) =
      liftEighty zeroOuterColumn := by
  have h := outer_link e
  have hi : Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) :=
    (root_predecessor_eighty_construct (fun _ => 0) (fun _ => 1)).1
  exact ⟨h,hi,rebuild_eq _ _ _ h⟩

#print axioms branch_zero_four_steps_iff
#print axioms branch_zero_incoming_iff
#print axioms branch_zero_two_links
end Rec0Rotation.CompactRootZeroLayer
