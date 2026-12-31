import CompactRootOneThirdLayer
import Lean.PrivateName

/-! Exact continuation of the fourth B-layer. The dead constant branch
and the constructive fifth layer are kept separate. -/
namespace Rec0Rotation.CompactRootOneFourthLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneThirdLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "oneFourthMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.cyclic_mono_constant))
macro "oneFourthExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))
macro "oneFourthLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

def deadProfile (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨0,0,0⟩
  | _ => ⟨0,1,0⟩

def turnColumn (i : Time80) : Nat :=
  if i.val%2=0 then 18 else 8

def turnProfile (f : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨(f (block i)).val,1,8+(f (block i)).val⟩
  | 1 => ⟨1,0,0⟩
  | 2 => ⟨0,1,0⟩
  | _ => ⟨1,0,0⟩

private theorem phase_step (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2=t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]
private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega
private theorem parity_index (j : Block) (r : Fin 4) :
    (index j r).val%2=r.val%2 := by dsimp [index]; omega
private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := by apply Fin.ext; dsimp [block,index]; omega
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

private theorem target_index (v : Block → Bit) (j : Block) (r : Fin 4) :
    fourthProfile v (index j r) =
      match r.val with
      | 0 => ⟨1,0,0⟩
      | 1 => ⟨0,1,0⟩
      | 2 => ⟨(v j).val,0,9-(v j).val⟩
      | _ => ⟨0,1,0⟩ := by
  have hb : (⟨(4*j.val+r.val)/4,by omega⟩ : Block)=j := by
    apply Fin.ext
    change (4*j.val+r.val)/4=j.val
    omega
  unfold fourthProfile
  rw [phase_index]
  change (match r.val with
      | 0 => (⟨1,0,0⟩ : Port)
      | 1 => ⟨0,1,0⟩
      | 2 => ⟨(v ⟨(4*j.val+r.val)/4,by omega⟩).val,0,
          9-(v ⟨(4*j.val+r.val)/4,by omega⟩).val⟩
      | _ => ⟨0,1,0⟩) = _
  rw [hb]

private theorem at_blocks (v : Block → Bit) (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y) (liftEighty (fourthProfile v)))
    (j : Block) :
    Step 0 (p (index j 0)) (y (index j 0)) (y (index j 1)) ⟨1,0,0⟩ ∧
    Step 1 (p (index j 1)) (y (index j 1)) (y (index j 2)) ⟨0,1,0⟩ ∧
    Step 2 (p (index j 2)) (y (index j 2)) (y (index j 3))
      ⟨(v j).val,0,9-(v j).val⟩ ∧
    Step 3 (p (index j 3)) (y (index j 3)) (y (index (nextBlock j) 0))
      ⟨0,1,0⟩ := by
  have hs (i : Time80) :
      Step i.val (p i) (y i) (y (next80 i)) (fourthProfile v i) := by
    exact oneFourthLiftedStep p (fourthProfile v) y h i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero,target_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,next_index_one,target_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,next_index_two,target_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,next_index_three,target_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 3))

private theorem local_constraints (v : Bit) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 x4 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨1,0,0⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨v.val,0,9-v.val⟩ ∧
      Step 3 p3 x3 x4 ⟨0,1,0⟩) :
    (v.val=0 → x0=9 ∨ x0=14) ∧
    (v.val=1 → x0=18) ∧ (v.val=0 → x4=9) := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have hv := v.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem zero_forced (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (hx : x0=9)
    (hs : Step 0 p0 x0 x1 ⟨1,0,0⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨0,0,9⟩ ∧
      Step 3 p3 x3 x4 ⟨0,1,0⟩) :
    p0=⟨1,0,0⟩ ∧ p1=⟨0,1,0⟩ ∧ p2=⟨0,0,0⟩ ∧ p3=⟨0,1,0⟩ ∧
    x0=9 ∧ x1=9 ∧ x2=9 ∧ x3=9 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | omega | (congr 1 <;> omega)

private theorem one_forced (f : Bit) (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat)
    (hf : p0.lo=f.val)
    (hs : Step 0 p0 x0 x1 ⟨1,0,0⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,0,8⟩ ∧
      Step 3 p3 x3 18 ⟨0,1,0⟩) :
    p0=⟨f.val,1,8+f.val⟩ ∧ p1=⟨1,0,0⟩ ∧ p2=⟨0,1,0⟩ ∧ p3=⟨1,0,0⟩ ∧
    x0=18 ∧ x1=8 ∧ x2=18 ∧ x3=8 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have hbit := f.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  change l0=f.val at hf
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | omega | (congr 1 <;> omega)

private theorem dead_steps :
    ∀ i, Step i.val (deadProfile i) 9 9 (fourthProfile (fun _ => 0) i) := by
  intro i
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (phase_step _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc <;>
    simp [deadProfile,fourthProfile,hc,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] <;>
    omega

private theorem turn_steps (f : Block → Bit) :
    ∀ i, Step i.val (turnProfile f i) (turnColumn i) (turnColumn (next80 i))
      (fourthProfile (fun _ => 1) i) := by
  intro i
  have hbit := (f (block i)).isLt
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  have hp : i.val%2=(i.val%4)%2 := by omega
  have hn : (next80 i).val%2=((i.val%4)+1)%2 := by dsimp [next80]; omega
  apply (phase_step _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc <;>
    simp [turnProfile,turnColumn,fourthProfile,hc,hp,hn,
      Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] <;>
    omega

private theorem lift_steps (p q : Time80 → Port) (x : Time80 → Nat)
    (h : ∀ i, Step i.val (p i) (x i) (x (next80 i)) (q i)) :
    Link (liftEighty p) (liftEighty x) (liftEighty q) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have hs := h j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht]
    using hs

/-- Exact incoming alternatives: a dead all-nine layer, or the constructive
turn family. Both alternatives use the actual cyclic column. -/
theorem fourth_incoming_iff (v : Block → Bit) (p : Time80 → Port) (y : Time80 → Nat) :
    Link (liftEighty p) (liftEighty y) (liftEighty (fourthProfile v)) ↔
    ((∀ j, v j=0) ∧ p=deadProfile ∧ y=(fun _ => 9)) ∨
    ((∀ j, v j=1) ∧ ∃ f : Block → Bit, p=turnProfile f ∧ y=turnColumn) := by
  constructor
  · intro h
    have hs (j : Block) := at_blocks v p y h j
    have hc (j : Block) := local_constraints (v j) _ _ _ _ _ _ _ _ _ (hs j)
    let a : Block → Bit := fun j => ⟨1-(v j).val,by omega⟩
    have hm (j : Block) : (a j).val ≤ (a (nextBlock j)).val := by
      have h0 := hc j
      have h1 := hc (nextBlock j)
      have hv := (v j).isLt
      have hn := (v (nextBlock j)).isLt
      dsimp [a]
      omega
    have ha : ∀ j, a j=a 0 := by exact oneFourthMono a hm
    have hv (j : Block) : v j=v 0 := by
      have hh := congrArg Fin.val (ha j)
      have h0 := (v 0).isLt
      have hj := (v j).isLt
      dsimp [a] at hh
      apply Fin.ext
      omega
    have hb : (v 0).val=0 ∨ (v 0).val=1 := by have := (v 0).isLt; omega
    rcases hb with hz|ho
    · have hz' (j : Block) : v j=0 := by apply Fin.ext; rw [hv j]; exact hz
      have hstart (j : Block) : y (index j 0)=9 := by
        let prev : Block := ⟨(j.val+19)%20,by omega⟩
        have he : nextBlock prev=j := by
          apply Fin.ext
          dsimp [nextBlock,prev]
          have := j.isLt
          omega
        have hh := (hc prev).2.2 (congrArg Fin.val (hz' prev))
        simpa only [he] using hh
      have hf (j : Block) := zero_forced _ _ _ _ _ _ _ _ _ (hstart j)
        (by simpa only [hz' j] using hs j)
      refine Or.inl ⟨hz',?_,?_⟩
      · apply oneFourthExt
        · intro j; simpa only [deadProfile,phase_index] using (hf j).1
        · intro j; simpa only [deadProfile,phase_index] using (hf j).2.1
        · intro j; simpa only [deadProfile,phase_index] using (hf j).2.2.1
        · intro j; simpa only [deadProfile,phase_index] using (hf j).2.2.2.1
      · apply oneFourthExt
        · intro j; exact (hf j).2.2.2.2.1
        · intro j; exact (hf j).2.2.2.2.2.1
        · intro j; exact (hf j).2.2.2.2.2.2.1
        · intro j; exact (hf j).2.2.2.2.2.2.2
    · have ho' (j : Block) : v j=1 := by apply Fin.ext; rw [hv j]; exact ho
      have hstart (j : Block) : y (index j 0)=18 :=
        (hc j).2.1 (congrArg Fin.val (ho' j))
      let f : Block → Bit := fun j =>
        ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
      have hf (j : Block) := one_forced (f j) _ _ _ _ _ _ _ _ rfl
        (by simpa only [ho' j,hstart (nextBlock j)] using hs j)
      refine Or.inr ⟨ho',f,?_,?_⟩
      · apply oneFourthExt
        · intro j; simpa only [turnProfile,phase_index,block_index] using (hf j).1
        · intro j; simpa only [turnProfile,phase_index,block_index] using (hf j).2.1
        · intro j; simpa only [turnProfile,phase_index,block_index] using (hf j).2.2.1
        · intro j; simpa only [turnProfile,phase_index,block_index] using (hf j).2.2.2.1
      · apply oneFourthExt
        · intro j; simpa only [turnColumn,parity_index] using (hf j).2.2.2.2.1
        · intro j; simpa only [turnColumn,parity_index] using (hf j).2.2.2.2.2.1
        · intro j; simpa only [turnColumn,parity_index] using (hf j).2.2.2.2.2.2.1
        · intro j; simpa only [turnColumn,parity_index] using (hf j).2.2.2.2.2.2.2
  · rintro (⟨hv,rfl,rfl⟩|⟨hv,f,rfl,rfl⟩)
    · have he : v=(fun _ => 0) := funext hv
      rw [he]
      exact lift_steps deadProfile (fourthProfile (fun _ => 0)) (fun _ => 9) dead_steps
    · have he : v=(fun _ => 1) := funext hv
      rw [he]
      exact lift_steps (turnProfile f) (fourthProfile (fun _ => 1)) turnColumn (turn_steps f)

private theorem dead_no_incoming (p : Time80 → Port) (z : Time80 → Nat) :
    ¬Link (liftEighty p) (liftEighty z) (liftEighty deadProfile) := by
  intro h
  have h1 : Step 1 (p 1) (z 1) (z 2) ⟨0,1,0⟩ := by
    exact oneFourthLiftedStep p deadProfile z h 1
  have h2 : Step 2 (p 2) (z 2) (z 3) ⟨0,0,0⟩ := by
    exact oneFourthLiftedStep p deadProfile z h 2
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h1 h2
  omega

/-- A further actual incoming Link removes the dead alternative. The
surviving free word f is retained without a donor or persistence premise. -/
theorem two_incoming_force_turn (v : Block → Bit)
    (p q : Time80 → Port) (y z : Time80 → Nat)
    (hin : Link (liftEighty p) (liftEighty y) (liftEighty (fourthProfile v)))
    (hout : Link (liftEighty q) (liftEighty z) (liftEighty p)) :
    (∀ j, v j=1) ∧ ∃ f : Block → Bit, p=turnProfile f ∧ y=turnColumn := by
  rcases (fourth_incoming_iff v p y).mp hin with ⟨_,hp,_⟩|hh
  · rw [hp] at hout
    exact False.elim (dead_no_incoming q z hout)
  · exact hh

/-- Exact constructive fifth Link and same-column inverse reconstruction.
The four inner Links are supplied by the preceding modules at v=1. -/
theorem turn_link_construct (f : Block → Bit) :
    Link (liftEighty (turnProfile f)) (liftEighty turnColumn)
      (liftEighty (fourthProfile (fun _ => 1))) ∧
    rebuild (liftEighty (turnProfile f)) (liftEighty (fourthProfile (fun _ => 1))) =
      liftEighty turnColumn := by
  have h := lift_steps (turnProfile f) (fourthProfile (fun _ => 1)) turnColumn (turn_steps f)
  exact ⟨h,rebuild_eq _ _ _ h⟩

#print axioms fourth_incoming_iff
#print axioms two_incoming_force_turn
#print axioms turn_link_construct
end Rec0Rotation.CompactRootOneFourthLayer
