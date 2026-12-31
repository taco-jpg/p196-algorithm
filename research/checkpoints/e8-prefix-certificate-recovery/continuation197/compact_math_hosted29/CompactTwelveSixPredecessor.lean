import CompactRootPredecessor
import Lean.PrivateName

/-! Original incoming columns for the 12/6 stock.
Two binary words are free for one Link. A second SAME incoming Link
forces the actual intermediate profile back to the stock. -/
namespace Rec0Rotation.CompactTwelveSixPredecessor
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

macro "twelveStepPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "twelveLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))
macro "twelveFourExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))
macro "twelvePhaseIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.phase_index))
macro "twelveBlockIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.block_index))
macro "twelveNextZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_zero))
macro "twelveNextOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_one))
macro "twelveNextTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_two))
macro "twelveNextThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_three))

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := twelvePhaseIndex j r
private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := twelveBlockIndex j r
private theorem next_index_zero (j : Block) :
    next80 (index j 0)=index j 1 := twelveNextZero j
private theorem next_index_one (j : Block) :
    next80 (index j 1)=index j 2 := twelveNextOne j
private theorem next_index_two (j : Block) :
    next80 (index j 2)=index j 3 := twelveNextTwo j
private theorem next_index_three (j : Block) :
    next80 (index j 3)=index (nextBlock j) 0 := twelveNextThree j

def stockProfile (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨1,1,3⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨1,1,3⟩
  | _ => ⟨0,0,0⟩

def stockColumn (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 12
  | 1 => 6
  | 2 => 12
  | _ => 6

def incomingProfile (e v : Block → Bit) (i : Time80) : Port :=
  let j := block i
  match i.val%4 with
  | 0 => ⟨(e j).val,1,2+(e j).val⟩
  | 1 => ⟨0,0,0⟩
  | 2 => ⟨(v j).val,1,4-(v j).val⟩
  | _ => ⟨0,0,0⟩

private theorem deleting_balance (p : Port) (x y l d : Nat)
    (h : Step 0 p x y ⟨l,1,d⟩) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay≤9 ∧
      x+p.lo=10*l+p.delay ∧ x+1+d=10*p.hi+y ∧ d≤y := by
  rcases p with ⟨lo,hi,delay⟩
  have hl := Nat.mod_add_div (x+lo) 10
  have hh := Nat.mod_add_div (x+1) 10
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  change lo≤1 ∧ hi≤1 ∧ delay≤9 ∧
    x+lo=10*l+delay ∧ x+1+d=10*hi+y ∧ d≤y
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem growing_balance (p : Port) (x y l d : Nat)
    (h : Step 2 p x y ⟨l,1,d⟩) :
    p.lo≤1 ∧ p.hi≤1 ∧ p.delay≤9 ∧
      x+1=10*p.hi+d ∧ 10*l≤x+p.lo ∧ x+p.lo≤10*l+9 ∧
      x+p.lo+p.delay=10*l+y := by
  rcases p with ⟨lo,hi,delay⟩
  have hl := Nat.mod_add_div (x+lo) 10
  have hh := Nat.mod_add_div (x+1) 10
  have hm : (x+lo)%10<10 := Nat.mod_lt _ (by decide)
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  change lo≤1 ∧ hi≤1 ∧ delay≤9 ∧
    x+1=10*hi+d ∧ 10*l≤x+lo ∧ x+lo≤10*l+9 ∧
    x+lo+delay=10*l+y
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem odd_balance (t : Nat) (ht : t%2=1)
    (p : Port) (x y : Nat) (h : Step t p x y ⟨0,0,0⟩) :
    p.lo≤1 ∧ p.hi=0 ∧ p.delay=0 ∧ x+p.lo≤9 ∧ y=2*x+p.lo := by
  rcases p with ⟨lo,hi,delay⟩
  have h4 : t%4≠0 := by omega
  have hl := Nat.mod_add_div (x+lo) 10
  have hh := Nat.mod_add_div x 10
  have hm : (x+lo)%10<10 := Nat.mod_lt _ (by decide)
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,ht,h4] at h
  change lo≤1 ∧ hi=0 ∧ delay=0 ∧ x+lo≤9 ∧ y=2*x+lo
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem stock_start (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨1,1,3⟩)
    (h1 : Step 1 p1 x1 x2 ⟨0,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨1,1,3⟩) :
    x0=12 ∧ x1=6 ∧ x2=12 ∧ p1=⟨0,0,0⟩ := by
  rcases p1 with ⟨lo1,hi1,delay1⟩
  have b0 := deleting_balance p0 x0 x1 1 3 h0
  have b1 := odd_balance 1 (by decide) ⟨lo1,hi1,delay1⟩ x1 x2 h1
  have b2 := growing_balance p2 x2 x3 1 3 h2
  dsimp only at b1
  refine ⟨?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · congr 1 <;> omega

private theorem stock_block_forced
    (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat) (e v : Bit)
    (hx4 : x4=12) (he : p0.lo=e.val) (hv : p2.lo=v.val)
    (hs : Step 0 p0 x0 x1 ⟨1,1,3⟩ ∧
      Step 1 p1 x1 x2 ⟨0,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,1,3⟩ ∧
      Step 3 p3 x3 x4 ⟨0,0,0⟩) :
    p0=⟨e.val,1,2+e.val⟩ ∧ p1=⟨0,0,0⟩ ∧
      p2=⟨v.val,1,4-v.val⟩ ∧ p3=⟨0,0,0⟩ ∧
      x0=12 ∧ x1=6 ∧ x2=12 ∧ x3=6 := by
  rcases p0 with ⟨lo0,hi0,delay0⟩
  rcases p1 with ⟨lo1,hi1,delay1⟩
  rcases p2 with ⟨lo2,hi2,delay2⟩
  rcases p3 with ⟨lo3,hi3,delay3⟩
  have b0 := deleting_balance _ x0 x1 1 3 hs.1
  have b1 := odd_balance 1 (by decide) _ x1 x2 hs.2.1
  have b2 := growing_balance _ x2 x3 1 3 hs.2.2.1
  have b3 := odd_balance 3 (by decide) _ x3 x4 hs.2.2.2
  have hstart := stock_start _ _ _ x0 x1 x2 x3 hs.1 hs.2.1 hs.2.2.1
  have he' := e.isLt
  have hv' := v.isLt
  change lo0=e.val at he
  change lo2=v.val at hv
  dsimp only at b0 b1 b2 b3
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | omega | (congr 1 <;> omega)

private theorem constructed_block (e v : Bit) :
    Step 0 ⟨e.val,1,2+e.val⟩ 12 6 ⟨1,1,3⟩ ∧
    Step 1 ⟨0,0,0⟩ 6 12 ⟨0,0,0⟩ ∧
    Step 2 ⟨v.val,1,4-v.val⟩ 12 6 ⟨1,1,3⟩ ∧
    Step 3 ⟨0,0,0⟩ 6 12 ⟨0,0,0⟩ := by
  have he : e.val=0 ∨ e.val=1 := by have := e.isLt; omega
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  rcases he with he|he <;> rcases hv with hv|hv
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,he,hv]

private theorem at_blocks (p q : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty q)) (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) (q (index j 0)) ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) (q (index j 1)) ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) (q (index j 2)) ∧
    Step 3 (p (index j 3)) (x (index j 3))
      (x (index (nextBlock j) 0)) (q (index j 3)) := by
  have hs (i : Time80) :
      Step i.val (p i) (x i) (x (next80 i)) (q i) :=
    twelveLiftedStep p q x h i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero] using
      (twelveStepPhase _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,next_index_one] using
      (twelveStepPhase _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,next_index_two] using
      (twelveStepPhase _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,next_index_three] using
      (twelveStepPhase _ _ _ _ _).mp (hs (index j 3))

private theorem lifted_link_of_steps (p q : Time80 → Port) (x : Time80 → Nat)
    (h : ∀ i, Step i.val (p i) (x i) (x (next80 i)) (q i)) :
    Link (liftEighty p) (liftEighty x) (liftEighty q) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have hh := h j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,
    clock,advance,h4,h2,ht] using hh

private theorem constructed_link (e v : Block → Bit) :
    Link (liftEighty (incomingProfile e v)) (liftEighty stockColumn)
      (liftEighty stockProfile) := by
  apply lifted_link_of_steps
  intro i
  let j := block i
  have hs := constructed_block (e j) (v j)
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  · have hi : i=index j 0 := by
      apply Fin.ext
      dsimp [index,j,block]
      omega
    rw [hi]
    apply (twelveStepPhase _ _ _ _ _).mpr
    simpa only [phase_index,next_index_zero,stockColumn,stockProfile,
      incomingProfile,block_index] using hs.1
  · have hi : i=index j 1 := by
      apply Fin.ext
      dsimp [index,j,block]
      omega
    rw [hi]
    apply (twelveStepPhase _ _ _ _ _).mpr
    simpa only [phase_index,next_index_one,stockColumn,stockProfile,
      incomingProfile,block_index] using hs.2.1
  · have hi : i=index j 2 := by
      apply Fin.ext
      dsimp [index,j,block]
      omega
    rw [hi]
    apply (twelveStepPhase _ _ _ _ _).mpr
    simpa only [phase_index,next_index_two,stockColumn,stockProfile,
      incomingProfile,block_index] using hs.2.2.1
  · have hi : i=index j 3 := by
      apply Fin.ext
      dsimp [index,j,block]
      omega
    rw [hi]
    apply (twelveStepPhase _ _ _ _ _).mpr
    simpa only [phase_index,next_index_three,stockColumn,stockProfile,
      incomingProfile,block_index] using hs.2.2.2

/-- Complete original incoming classification for the 80-periodic 12/6 stock. -/
theorem twelve_six_predecessor_eighty_iff
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty stockProfile) ↔
      x=stockColumn ∧ ∃ e v : Block → Bit, p=incomingProfile e v := by
  constructor
  · intro h
    have hs (j : Block) :
        Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) ⟨1,1,3⟩ ∧
        Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨0,0,0⟩ ∧
        Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) ⟨1,1,3⟩ ∧
        Step 3 (p (index j 3)) (x (index j 3))
          (x (index (nextBlock j) 0)) ⟨0,0,0⟩ := by
      simpa only [stockProfile,phase_index] using at_blocks p stockProfile x h j
    have hx (j : Block) : x (index j 0)=12 :=
      (stock_start _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1).1
    let e : Block → Bit := fun j =>
      ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
    let v : Block → Bit := fun j =>
      ⟨(p (index j 2)).lo,by have hh := (hs j).2.2.1.1.1; omega⟩
    have hd (j : Block) := stock_block_forced _ _ _ _ _ _ _ _ _
      (e j) (v j) (hx (nextBlock j)) rfl rfl (hs j)
    refine ⟨?_,e,v,?_⟩
    · apply twelveFourExt
      · intro j
        change x (index j 0) = stockColumn (index j 0)
        simpa only [stockColumn,phase_index] using (hd j).2.2.2.2.1
      · intro j
        change x (index j 1) = stockColumn (index j 1)
        simpa only [stockColumn,phase_index] using (hd j).2.2.2.2.2.1
      · intro j
        change x (index j 2) = stockColumn (index j 2)
        simpa only [stockColumn,phase_index] using (hd j).2.2.2.2.2.2.1
      · intro j
        change x (index j 3) = stockColumn (index j 3)
        simpa only [stockColumn,phase_index] using (hd j).2.2.2.2.2.2.2
    · apply twelveFourExt
      · intro j
        change p (index j 0) = incomingProfile e v (index j 0)
        simpa only [incomingProfile,phase_index,block_index] using (hd j).1
      · intro j
        change p (index j 1) = incomingProfile e v (index j 1)
        simpa only [incomingProfile,phase_index,block_index] using (hd j).2.1
      · intro j
        change p (index j 2) = incomingProfile e v (index j 2)
        simpa only [incomingProfile,phase_index,block_index] using (hd j).2.2.1
      · intro j
        change p (index j 3) = incomingProfile e v (index j 3)
        simpa only [incomingProfile,phase_index,block_index] using (hd j).2.2.2.1
  · rintro ⟨rfl,e,v,rfl⟩
    exact constructed_link e v

private theorem outer_block_constraints
    (e v : Bit) (p0 p1 p2 p3 : Port) (y0 y1 y2 y3 y4 : Nat)
    (hs : Step 0 p0 y0 y1 ⟨e.val,1,2+e.val⟩ ∧
      Step 1 p1 y1 y2 ⟨0,0,0⟩ ∧
      Step 2 p2 y2 y3 ⟨v.val,1,4-v.val⟩ ∧
      Step 3 p3 y3 y4 ⟨0,0,0⟩) :
    v.val=1 ∧ y0=3+9*e.val ∧ 4≤y4 := by
  have b0 := deleting_balance p0 y0 y1 e.val (2+e.val) hs.1
  have b1 := odd_balance 1 (by decide) p1 y1 y2 hs.2.1
  have b2 := growing_balance p2 y2 y3 v.val (4-v.val) hs.2.2.1
  have b3 := odd_balance 3 (by decide) p3 y3 y4 hs.2.2.2
  have he : e.val=0 ∨ e.val=1 := by have := e.isLt; omega
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  rcases he with he|he <;> rcases hv with hv|hv
  all_goals
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem incoming_words_forced (e v : Block → Bit)
    (q : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty q) (liftEighty y) (liftEighty (incomingProfile e v))) :
    (∀ j, e j=1) ∧ ∀ j, v j=1 := by
  have hs (j : Block) :
      Step 0 (q (index j 0)) (y (index j 0)) (y (index j 1))
        ⟨(e j).val,1,2+(e j).val⟩ ∧
      Step 1 (q (index j 1)) (y (index j 1)) (y (index j 2)) ⟨0,0,0⟩ ∧
      Step 2 (q (index j 2)) (y (index j 2)) (y (index j 3))
        ⟨(v j).val,1,4-(v j).val⟩ ∧
      Step 3 (q (index j 3)) (y (index j 3))
        (y (index (nextBlock j) 0)) ⟨0,0,0⟩ := by
    simpa only [incomingProfile,phase_index,block_index] using
      at_blocks q (incomingProfile e v) y h j
  have hc (j : Block) :=
    outer_block_constraints (e j) (v j) _ _ _ _ _ _ _ _ _ (hs j)
  have he_next (j : Block) : e (nextBlock j)=1 := by
    have hlo := (hc j).2.2
    have hstart := (hc (nextBlock j)).2.1
    have hb := (e (nextBlock j)).isLt
    apply Fin.ext
    change (e (nextBlock j)).val=1
    omega
  refine ⟨?_,?_⟩
  · intro j
    let prev : Block := ⟨(j.val+19)%20,by omega⟩
    have hp : nextBlock prev=j := by
      apply Fin.ext
      dsimp [nextBlock,prev]
      have := j.isLt
      omega
    simpa only [hp] using he_next prev
  · intro j
    apply Fin.ext
    exact (hc j).1

private theorem incoming_ones :
    incomingProfile (fun _ => 1) (fun _ => 1)=stockProfile := by
  funext i
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  all_goals simp [incomingProfile,stockProfile,hc]

/-- A second SAME original incoming Link forces the intermediate stock
profile itself. The conclusion includes its exact 12/6 inner column. -/
theorem twelve_six_two_column_return
    (p q : Time80 → Port) (x y : Time80 → Nat)
    (hin : Link (liftEighty p) (liftEighty x) (liftEighty stockProfile))
    (hout : Link (liftEighty q) (liftEighty y) (liftEighty p)) :
    p=stockProfile ∧ x=stockColumn := by
  have hi := (twelve_six_predecessor_eighty_iff p x).mp hin
  obtain ⟨e,v,hp⟩ := hi.2
  have hw := incoming_words_forced e v q y (by simpa only [hp] using hout)
  have he : e=(fun _ => 1) := funext hw.1
  have hv : v=(fun _ => 1) := funext hw.2
  refine ⟨?_,hi.1⟩
  rw [hp,he,hv,incoming_ones]

#print axioms twelve_six_predecessor_eighty_iff
#print axioms twelve_six_two_column_return
end Rec0Rotation.CompactTwelveSixPredecessor
