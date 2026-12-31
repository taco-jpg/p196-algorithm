import CompactRootZeroSecondLayer
import CompactRootOneThirdLayer
import Lean.PrivateName

/-! One further original incoming Link in the zero branch.
The necessity argument retains the cyclic20 seam. The constructive family
has a common outer profile with the one-branch family at h=1. -/
namespace Rec0Rotation.CompactRootZeroThirdLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootZeroSecondLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "zeroThirdOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.phase_step))
macro "zeroThirdOriginalLift" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.lifted_step))
macro "zeroThirdOriginalExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.four_ext))
macro "zeroThirdCyclicMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.cyclic_mono_constant))

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

def zeroThirdColumn (h : Block → Bit) (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 9
  | 1 => 10
  | 2 => 0
  | _ => 4+5*(h (block i)).val

def zeroThirdProfile (h v : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨(v (block i)).val,0,4+5*(h (block i)).val-(v (block i)).val⟩
  | _ => ⟨0,(h (block i)).val,0⟩

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega

private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := by
  apply Fin.ext
  dsimp [block,index]
  omega

private theorem second_profile_index (e a b : Block → Bit)
    (j : Block) (r : Fin 4) :
    zeroSecondProfile e a b (index j r) =
      match r.val with
      | 0 => ⟨(a j).val,(e j).val,(a j).val-(e j).val⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨0,1,1-(e (nextBlock j)).val+5*(b j).val⟩
      | _ => ⟨(e (nextBlock j)).val,1-(e (nextBlock j)).val+(b j).val,0⟩ := by
  unfold zeroSecondProfile
  rw [phase_index]
  change (match r.val with
      | 0 => (⟨(a (block (index j r))).val,(e (block (index j r))).val,
          (a (block (index j r))).val-(e (block (index j r))).val⟩ : Port)
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨0,1,1-(e (nextBlock (block (index j r)))).val+
          5*(b (block (index j r))).val⟩
      | _ => ⟨(e (nextBlock (block (index j r)))).val,
          1-(e (nextBlock (block (index j r)))).val+
          (b (block (index j r))).val,0⟩) = _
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

private theorem at_blocks (e a b : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroSecondProfile e a b))) (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1))
      ⟨(a j).val,(e j).val,(a j).val-(e j).val⟩ ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨1,0,0⟩ ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3))
      ⟨0,1,1-(e (nextBlock j)).val+5*(b j).val⟩ ∧
    Step 3 (p (index j 3)) (x (index j 3)) (x (index (nextBlock j) 0))
      ⟨(e (nextBlock j)).val,1-(e (nextBlock j)).val+(b j).val,0⟩ := by
  have hs : ∀ i, Step i.val (p i) (x i) (x (next80 i))
      (zeroSecondProfile e a b i) :=
    zeroThirdOriginalLift p (zeroSecondProfile e a b) x h
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,second_profile_index,next_index_zero] using
      (zeroThirdOriginalPhase _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,second_profile_index,next_index_one] using
      (zeroThirdOriginalPhase _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,second_profile_index,next_index_two] using
      (zeroThirdOriginalPhase _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,second_profile_index,next_index_three] using
      (zeroThirdOriginalPhase _ _ _ _ _).mp (hs (index j 3))

private theorem start_constraints (e E a b : Bit)
    (hea : e.val ≤ a.val) (hbE : b.val ≤ E.val)
    (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨a.val,e.val,a.val-e.val⟩)
    (h1 : Step 1 p1 x1 x2 ⟨1,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨0,1,1-E.val+5*b.val⟩) :
    e.val ≤ E.val ∧ b.val=0 ∧
      (E.val=0 → a.val=1) ∧
      x0=9*(a.val+E.val) ∧ x1=10-E.val ∧ x2=9*E.val := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  have he : e.val=0 ∨ e.val=1 := by have := e.isLt; omega
  have hE : E.val=0 ∨ E.val=1 := by have := E.isLt; omega
  have ha : a.val=0 ∨ a.val=1 := by have := a.isLt; omega
  have hb : b.val=0 ∨ b.val=1 := by have := b.isLt; omega
  rcases he with he|he <;> rcases hE with hE|hE <;>
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    simp_all [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] <;> omega

private theorem phase_three_one_exit (p : Port) (x y : Nat)
    (h : Step 3 p x y ⟨1,0,0⟩) : y≤17 := by
  rcases p with ⟨lo,hi,delay⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  omega

/-- A further original incoming Link forces the zero branch and both
source-carry choices. The monotonicity is on the same cyclic20 e word. -/
theorem zero_third_forces_zero_word (e a b : Block → Bit)
    (hc : ZeroSecondCompatible e a b)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroSecondProfile e a b))) :
    ∀ j, e j=0 ∧ a j=1 ∧ b j=0 := by
  have hs (j : Block) := at_blocks e a b p x h j
  have hf (j : Block) := start_constraints
    (e j) (e (nextBlock j)) (a j) (b j) (hc j).1 (hc j).2
    _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
  have hm : ∀ j, (e j).val ≤ (e (nextBlock j)).val := fun j => (hf j).1
  have hconst : ∀ j, e j=e 0 := zeroThirdCyclicMono e hm
  have hb (j : Block) : b j=0 := Fin.ext ((hf j).2.1)
  have he0 : e (0 : Block)=0 := by
    by_cases hn : e (0 : Block)=0
    · exact hn
    · exfalso
      have ho : e (0 : Block)=1 := by
        apply Fin.ext
        change (e (0 : Block)).val=1
        have hh := (e (0 : Block)).isLt
        have hne : (e (0 : Block)).val≠0 := by
          intro hz
          exact hn (Fin.ext hz)
        omega
      have he (j : Block) : e j=1 := (hconst j).trans ho
      have ha (j : Block) : a j=1 := by
        apply Fin.ext
        change (a j).val=1
        have hh := (a j).isLt
        have hh' := (hc j).1
        have he' : (e j).val=1 := congrArg Fin.val (he j)
        omega
      have h3 : Step 3 (p (index 0 3)) (x (index 0 3))
          (x (index (nextBlock 0) 0)) ⟨1,0,0⟩ := by
        simpa only [he (nextBlock 0),hb 0] using (hs 0).2.2.2
      have hu := phase_three_one_exit _ _ _ h3
      have hx : x (index (nextBlock 0) 0)=18 := by
        simpa only [ha (nextBlock 0),he (nextBlock (nextBlock 0))]
          using (hf (nextBlock 0)).2.2.2.1
      omega
  have he (j : Block) : e j=0 := (hconst j).trans he0
  intro j
  have hE : (e (nextBlock j)).val=0 := congrArg Fin.val (he (nextBlock j))
  exact ⟨he j,Fin.ext ((hf j).2.2.1 hE),hb j⟩

private theorem scalar_steps (h v : Bit) :
    Step 0 ⟨1,0,0⟩ 9 10 ⟨1,0,1⟩ ∧
    Step 1 ⟨0,1,0⟩ 10 0 ⟨1,0,0⟩ ∧
    Step 2 ⟨v.val,0,4+5*h.val-v.val⟩ 0 (4+5*h.val) ⟨0,1,1⟩ ∧
    Step 3 ⟨0,h.val,0⟩ (4+5*h.val) 9 ⟨0,1,0⟩ := by
  have hh : h.val=0 ∨ h.val=1 := by have := h.isLt; omega
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  rcases hh with hh|hh <;> rcases hv with hv|hv <;>
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hh,hv]

private theorem four_steps_iff (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨1,0,1⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨0,1,1⟩ ∧
      Step 3 p3 x3 9 ⟨0,1,0⟩) ↔
    ∃ h v : Bit,
      x0=9 ∧ x1=10 ∧ x2=0 ∧ x3=4+5*h.val ∧
      p0=⟨1,0,0⟩ ∧ p1=⟨0,1,0⟩ ∧
      p2=⟨v.val,0,4+5*h.val-v.val⟩ ∧ p3=⟨0,h.val,0⟩ := by
  constructor
  · intro hs
    have ht := start_constraints (0 : Bit) 0 1 0 (by decide) (by decide)
      _ _ _ _ _ _ _ hs.1 hs.2.1 hs.2.2.1
    have hx0 : x0=9 := ht.2.2.2.1
    have hx1 : x1=10 := ht.2.2.2.2.1
    have hx2 : x2=0 := ht.2.2.2.2.2
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hx0,hx1,hx2] at hs
    refine ⟨⟨h3,by omega⟩,⟨l2,by omega⟩,hx0,hx1,hx2,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (congr 1 <;> omega)
  · rintro ⟨h,v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact scalar_steps h v

private theorem all_steps (h v : Block → Bit) :
    ∀ i, Step i.val (zeroThirdProfile h v i) (zeroThirdColumn h i)
      (zeroThirdColumn h (next80 i))
      (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0) i) := by
  intro i
  have hs := scalar_steps (h (block i)) (v (block i))
  have hr : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (zeroThirdOriginalPhase _ _ _ _ _).mpr
  rcases hr with hr|hr|hr|hr
  · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
    simpa only [zeroThirdProfile,zeroThirdColumn,zeroSecondProfile,hr,hn] using hs.1
  · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
    simpa only [zeroThirdProfile,zeroThirdColumn,zeroSecondProfile,hr,hn] using hs.2.1
  · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
    have hb : block (next80 i)=block i := by
      apply Fin.ext
      dsimp [block,next80]
      omega
    simpa only [zeroThirdProfile,zeroThirdColumn,zeroSecondProfile,hr,hn,hb]
      using hs.2.2.1
  · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
    simpa only [zeroThirdProfile,zeroThirdColumn,zeroSecondProfile,hr,hn] using hs.2.2.2

private theorem incoming_link (h v : Block → Bit) :
    Link (liftEighty (zeroThirdProfile h v)) (liftEighty (zeroThirdColumn h))
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have hs := all_steps h v j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,
    clock,advance,h4,h2,ht] using hs

private theorem fixed_incoming_iff (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ↔
    ∃ h v : Block → Bit, p=zeroThirdProfile h v ∧ x=zeroThirdColumn h := by
  constructor
  · intro hlink
    have hs (j : Block) :
        Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) ⟨1,0,1⟩ ∧
        Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨1,0,0⟩ ∧
        Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) ⟨0,1,1⟩ ∧
        Step 3 (p (index j 3)) (x (index j 3))
          (x (index (nextBlock j) 0)) ⟨0,1,0⟩ :=
      at_blocks (fun _ => 0) (fun _ => 1) (fun _ => 0) p x hlink j
    have hstart (j : Block) : x (index j 0)=9 := by
      have ht := start_constraints (0 : Bit) 0 1 0 (by decide) (by decide)
        _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
      exact ht.2.2.2.1
    let h : Block → Bit := fun j =>
      ⟨(p (index j 3)).hi,by have hj := (hs j).2.2.2.1.2.1; omega⟩
    let v : Block → Bit := fun j =>
      ⟨(p (index j 2)).lo,by have hj := (hs j).2.2.1.1.1; omega⟩
    have hf (j : Block) :
        p (index j 0)=⟨1,0,0⟩ ∧ p (index j 1)=⟨0,1,0⟩ ∧
        p (index j 2)=⟨(v j).val,0,4+5*(h j).val-(v j).val⟩ ∧
        p (index j 3)=⟨0,(h j).val,0⟩ ∧
        x (index j 0)=9 ∧ x (index j 1)=10 ∧ x (index j 2)=0 ∧
        x (index j 3)=4+5*(h j).val := by
      have h3 : Step 3 (p (index j 3)) (x (index j 3)) 9 ⟨0,1,0⟩ := by
        simpa only [hstart (nextBlock j)] using (hs j).2.2.2
      obtain ⟨u,w,hx0,hx1,hx2,hx3,hp0,hp1,hp2,hp3⟩ :=
        (four_steps_iff _ _ _ _ _ _ _ _).mp
          ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1,h3⟩
      have hu : u=h j := by
        apply Fin.ext
        change u.val=(p (index j 3)).hi
        exact (congrArg Port.hi hp3).symm
      have hw : w=v j := by
        apply Fin.ext
        change w.val=(p (index j 2)).lo
        exact (congrArg Port.lo hp2).symm
      subst u
      subst w
      exact ⟨hp0,hp1,hp2,hp3,hx0,hx1,hx2,hx3⟩
    refine ⟨h,v,?_,?_⟩
    · apply zeroThirdOriginalExt
      · intro j
        change p (index j 0)=zeroThirdProfile h v (index j 0)
        simpa only [zeroThirdProfile,phase_index,block_index] using (hf j).1
      · intro j
        change p (index j 1)=zeroThirdProfile h v (index j 1)
        simpa only [zeroThirdProfile,phase_index,block_index] using (hf j).2.1
      · intro j
        change p (index j 2)=zeroThirdProfile h v (index j 2)
        simpa only [zeroThirdProfile,phase_index,block_index] using (hf j).2.2.1
      · intro j
        change p (index j 3)=zeroThirdProfile h v (index j 3)
        simpa only [zeroThirdProfile,phase_index,block_index] using (hf j).2.2.2.1
    · apply zeroThirdOriginalExt
      · intro j
        change x (index j 0)=zeroThirdColumn h (index j 0)
        simpa only [zeroThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.1
      · intro j
        change x (index j 1)=zeroThirdColumn h (index j 1)
        simpa only [zeroThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.2.1
      · intro j
        change x (index j 2)=zeroThirdColumn h (index j 2)
        simpa only [zeroThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.2.2.1
      · intro j
        change x (index j 3)=zeroThirdColumn h (index j 3)
        simpa only [zeroThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.2.2.2
  · rintro ⟨h,v,rfl,rfl⟩
    exact incoming_link h v

/-- The complete further incoming-Link family, with the prior compatible
parameters forced rather than replaced by a free temporal profile. -/
theorem zero_third_incoming_iff (e a b : Block → Bit)
    (hc : ZeroSecondCompatible e a b)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroSecondProfile e a b)) ↔
    (∀ j, e j=0 ∧ a j=1 ∧ b j=0) ∧
      ∃ h v : Block → Bit, p=zeroThirdProfile h v ∧ x=zeroThirdColumn h := by
  constructor
  · intro h
    have hz := zero_third_forces_zero_word e a b hc p x h
    have he : e=(fun _ => 0) := funext (fun j => (hz j).1)
    have ha : a=(fun _ => 1) := funext (fun j => (hz j).2.1)
    have hb : b=(fun _ => 0) := funext (fun j => (hz j).2.2)
    have ht : Link (liftEighty p) (liftEighty x)
        (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) := by
      simpa only [he,ha,hb] using h
    exact ⟨hz,(fixed_incoming_iff p x).mp ht⟩
  · rintro ⟨hz,h,v,rfl,rfl⟩
    have he : e=(fun _ => 0) := funext (fun j => (hz j).1)
    have ha : a=(fun _ => 1) := funext (fun j => (hz j).2.1)
    have hb : b=(fun _ => 0) := funext (fun j => (hz j).2.2)
    simpa only [he,ha,hb] using incoming_link h v

/-- Every h,v supplies four exact original Links into the fixed root.
The original inverse uses the same outer Link. No donor is identified. -/
theorem zero_third_four_links (h v : Block → Bit) :
    Link (liftEighty (zeroThirdProfile h v)) (liftEighty (zeroThirdColumn h))
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ∧
    Link (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0)))
      (liftEighty (zeroSecondColumn (fun _ => 0) (fun _ => 0)))
      (liftEighty (zeroOuterProfile (fun _ => 0))) ∧
    Link (liftEighty (zeroOuterProfile (fun _ => 0))) (liftEighty zeroOuterColumn)
      (liftEighty branchZeroInner) ∧
    Link (liftEighty branchZeroInner) (liftEighty branchZeroInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (zeroThirdProfile h v))
      (liftEighty (zeroSecondProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) =
        liftEighty (zeroThirdColumn h) := by
  have hc : ZeroSecondCompatible (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
    intro j
    exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  have hn := incoming_link h v
  have hi := zero_second_three_links (fun _ => 0) (fun _ => 1) (fun _ => 0) hc
  exact ⟨hn,hi.1,hi.2.1,hi.2.2.1,rebuild_eq _ _ _ hn⟩

/-- The h=1 choice is exactly the one-branch fourth profile.
This identifies the port interface; both column functions retain their definitions. -/
theorem zero_third_common_profile (v : Block → Bit) :
    zeroThirdProfile (fun _ => 1) v =
      Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v := by
  funext i
  rfl

#print axioms zero_third_forces_zero_word
#print axioms zero_third_incoming_iff
#print axioms zero_third_four_links
#print axioms zero_third_common_profile
end Rec0Rotation.CompactRootZeroThirdLayer
