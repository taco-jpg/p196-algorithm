import CompactFixedRootCenter
import W20Spatial.Inverse

/-! Exact eighty-periodic columns immediately outside the fixed root.
The two binary words are independent until another outer column is imposed.
The last phase reads the NEXT block, including block 19 followed by block 0. -/
namespace Rec0Rotation.CompactRootPredecessor
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFixedRootCenter
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

abbrev Block := Fin 20
abbrev Bit := Fin 2
abbrev Time80 := Fin 80

private def block (i : Time80) : Block := ⟨i.val / 4, by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20, by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 :=
  ⟨4*j.val+r.val, by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80, by omega⟩

def liftEighty {α : Type} (f : Time80 → α) : Time → α :=
  fun i => f ⟨i.val%80, by omega⟩

def predecessorColumn (a : Block → Bit) (i : Time80) : Nat :=
  let j := block i
  match i.val%4 with
  | 0 => 13+5*(a j).val
  | 1 => 4+5*(a j).val
  | 2 => 9
  | _ => 6+2*(a (nextBlock j)).val

def predecessorProfile (a e : Block → Bit) (i : Time80) : Port :=
  let j := block i
  match i.val%4 with
  | 0 => ⟨(e j).val, 1, 3+5*(a j).val+(e j).val⟩
  | 1 => ⟨0, (a j).val, 0⟩
  | 2 => ⟨1, 0, 6+2*(a (nextBlock j)).val⟩
  | _ => ⟨(a (nextBlock j)).val, 0, 0⟩

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4 = r.val := by
  dsimp [index]
  omega

private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r) = j := by
  apply Fin.ext
  dsimp [block,index]
  omega

private theorem root_index (j : Block) (r : Fin 4) :
    rootPort (index j r).val = rootPort r.val := by
  simp only [rootPort,phase_index,Nat.mod_eq_of_lt r.isLt]

private theorem next_index_zero (j : Block) :
    next80 (index j 0) = index j 1 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_one (j : Block) :
    next80 (index j 1) = index j 2 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_two (j : Block) :
    next80 (index j 2) = index j 3 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_three (j : Block) :
    next80 (index j 3) = index (nextBlock j) 0 := by
  apply Fin.ext
  dsimp [next80,index,nextBlock]
  omega

private theorem step_phase (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2 = t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]

private theorem block_steps (a b e : Bit) :
    Step 0 ⟨e.val,1,3+5*a.val+e.val⟩ (13+5*a.val) (4+5*a.val) (rootPort 0) ∧
    Step 1 ⟨0,a.val,0⟩ (4+5*a.val) 9 (rootPort 1) ∧
    Step 2 ⟨1,0,6+2*b.val⟩ 9 (6+2*b.val) (rootPort 2) ∧
    Step 3 ⟨b.val,0,0⟩ (6+2*b.val) (13+5*b.val) (rootPort 3) := by
  have ha := a.isLt
  have hb := b.isLt
  have he := e.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,rootPort]
  omega

private theorem start_cases (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 (rootPort 0))
    (h1 : Step 1 p1 x1 x2 (rootPort 1))
    (h2 : Step 2 p2 x2 x3 (rootPort 2)) :
    x0 = 13 ∨ x0 = 18 := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,rootPort] at h0 h1 h2
  omega

private theorem block_forced
    (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat) (a b e : Bit)
    (hx0 : x0 = 13+5*a.val) (hx4 : x4 = 13+5*b.val)
    (he : p0.lo = e.val)
    (hs : Step 0 p0 x0 x1 (rootPort 0) ∧
      Step 1 p1 x1 x2 (rootPort 1) ∧
      Step 2 p2 x2 x3 (rootPort 2) ∧
      Step 3 p3 x3 x4 (rootPort 3)) :
    p0 = ⟨e.val,1,3+5*a.val+e.val⟩ ∧
    p1 = ⟨0,a.val,0⟩ ∧
    p2 = ⟨1,0,6+2*b.val⟩ ∧
    p3 = ⟨b.val,0,0⟩ ∧
    x0 = 13+5*a.val ∧ x1 = 4+5*a.val ∧ x2 = 9 ∧ x3 = 6+2*b.val := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have ha := a.isLt
  have hb := b.isLt
  have he' := e.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,rootPort] at hs
  change l0 = e.val at he
  have hb_cases : b.val = 0 ∨ b.val = 1 := by omega
  have hh_cases : h3 = 0 ∨ h3 = 1 := by omega
  rcases hb_cases with hb0|hb1 <;> rcases hh_cases with hh0|hh1
  all_goals
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | omega | (congr 1 <;> omega)

private theorem at_blocks (p : Time80 → Port) (x : Time80 → Nat)
    (h : ∀ i, Step i.val (p i) (x i) (x (next80 i)) (rootPort i.val))
    (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) (rootPort 0) ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) (rootPort 1) ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3)) (rootPort 2) ∧
    Step 3 (p (index j 3)) (x (index j 3))
      (x (index (nextBlock j) 0)) (rootPort 3) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,root_index,next_index_zero] using
      (step_phase _ _ _ _ _).mp (h (index j 0))
  · simpa only [phase_index,root_index,next_index_one] using
      (step_phase _ _ _ _ _).mp (h (index j 1))
  · simpa only [phase_index,root_index,next_index_two] using
      (step_phase _ _ _ _ _).mp (h (index j 2))
  · simpa only [phase_index,root_index,next_index_three] using
      (step_phase _ _ _ _ _).mp (h (index j 3))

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

private theorem constructed_steps (a e : Block → Bit) :
    ∀ i, Step i.val (predecessorProfile a e i) (predecessorColumn a i)
      (predecessorColumn a (next80 i)) (rootPort i.val) := by
  intro i
  let j := block i
  have hs := block_steps (a j) (a (nextBlock j)) (e j)
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  · have hi : i = index j 0 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (step_phase _ _ _ _ _).mpr
    simpa only [phase_index,root_index,next_index_zero,
      predecessorProfile,predecessorColumn,block_index] using hs.1
  · have hi : i = index j 1 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (step_phase _ _ _ _ _).mpr
    simpa only [phase_index,root_index,next_index_one,
      predecessorProfile,predecessorColumn,block_index] using hs.2.1
  · have hi : i = index j 2 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (step_phase _ _ _ _ _).mpr
    simpa only [phase_index,root_index,next_index_two,
      predecessorProfile,predecessorColumn,block_index] using hs.2.2.1
  · have hi : i = index j 3 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (step_phase _ _ _ _ _).mpr
    simpa only [phase_index,root_index,next_index_three,
      predecessorProfile,predecessorColumn,block_index] using hs.2.2.2

private theorem steps_iff (p : Time80 → Port) (x : Time80 → Nat) :
    (∀ i, Step i.val (p i) (x i) (x (next80 i)) (rootPort i.val)) ↔
      ∃ a e : Block → Bit, p = predecessorProfile a e ∧ x = predecessorColumn a := by
  constructor
  · intro h
    have hc (j : Block) : x (index j 0) = 13 ∨ x (index j 0) = 18 :=
      start_cases _ _ _ _ _ _ _ (at_blocks p x h j).1
        (at_blocks p x h j).2.1 (at_blocks p x h j).2.2.1
    let a : Block → Bit := fun j =>
      ⟨(x (index j 0)-13)/5, by have hj := hc j; omega⟩
    let e : Block → Bit := fun j =>
      ⟨(p (index j 0)).lo, by have hj := (h (index j 0)).1.1; omega⟩
    have ha (j : Block) : x (index j 0) = 13+5*(a j).val := by
      have hj := hc j
      dsimp [a]
      omega
    have hb (j : Block) := block_forced _ _ _ _ _ _ _ _ _
      (a j) (a (nextBlock j)) (e j) (ha j) (ha (nextBlock j)) rfl
      (at_blocks p x h j)
    refine ⟨a,e,?_,?_⟩
    · apply four_ext
      · intro j
        simpa only [predecessorProfile,block_index,phase_index] using (hb j).1
      · intro j
        simpa only [predecessorProfile,block_index,phase_index] using (hb j).2.1
      · intro j
        simpa only [predecessorProfile,block_index,phase_index] using (hb j).2.2.1
      · intro j
        simpa only [predecessorProfile,block_index,phase_index] using (hb j).2.2.2.1
    · apply four_ext
      · intro j
        simpa only [predecessorColumn,block_index,phase_index] using (hb j).2.2.2.2.1
      · intro j
        simpa only [predecessorColumn,block_index,phase_index] using (hb j).2.2.2.2.2.1
      · intro j
        simpa only [predecessorColumn,block_index,phase_index] using (hb j).2.2.2.2.2.2.1
      · intro j
        simpa only [predecessorColumn,block_index,phase_index] using (hb j).2.2.2.2.2.2.2
  · rintro ⟨a,e,rfl,rfl⟩
    exact constructed_steps a e

private theorem lift_link_iff (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (fun i => rootPort i.val) ↔
      ∀ i, Step i.val (p i) (x i) (x (next80 i)) (rootPort i.val) := by
  constructor
  · intro h i
    have hi : i.val < 240 := by have := i.isLt; omega
    have h0 := h ⟨i.val,hi⟩
    have hm : i.val%80 = i.val := Nat.mod_eq_of_lt i.isLt
    have ht : ((i.val+1)%240)%80 = (i.val+1)%80 := by omega
    simpa only [liftEighty,tick,next80,hm,ht] using h0
  · intro h i
    let j : Time80 := ⟨i.val%80,by omega⟩
    have h0 := h j
    have h4 : (i.val%80)%4 = i.val%4 := by omega
    have h2 : (i.val%80)%2 = i.val%2 := by omega
    have ht : ((i.val+1)%240)%80 = (i.val%80+1)%80 := by omega
    simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,
      clock,advance,rootPort,h4,h2,ht] using h0

/-- A complete necessary-and-sufficient parametrization of eighty-periodic
original Link predecessors of the fixed root. Both carry fields and the
independent low-carry word e are retained. No donor identification is assumed. -/
theorem root_predecessor_eighty_iff (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (fun i => rootPort i.val) ↔
      ∃ a e : Block → Bit, p = predecessorProfile a e ∧ x = predecessorColumn a :=
  (lift_link_iff p x).trans (steps_iff p x)

/-- Every binary block word gives an actual original Link. Its column is
exactly the existing inverse reconstruction, including the 79-to-0 seam. -/
theorem root_predecessor_eighty_construct (a e : Block → Bit) :
    Link (liftEighty (predecessorProfile a e))
      (liftEighty (predecessorColumn a)) (fun i => rootPort i.val) ∧
    rebuild (liftEighty (predecessorProfile a e)) (fun i => rootPort i.val) =
      liftEighty (predecessorColumn a) := by
  have h := (root_predecessor_eighty_iff _ _).mpr ⟨a,e,rfl,rfl⟩
  exact ⟨h,rebuild_eq _ _ _ h⟩

#print axioms root_predecessor_eighty_iff
#print axioms root_predecessor_eighty_construct
end Rec0Rotation.CompactRootPredecessor

/-! Additive outward compatibility: a second actual period80 column
forces the innermost binary words to one of two constant choices. -/
namespace Rec0Rotation.CompactRootPredecessor
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFixedRootCenter
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem outer_block_constraints
    (a b e : Bit) (p0 p1 p2 p3 : Port) (y0 y1 y2 y3 y4 : Nat)
    (hs :
      Step 0 p0 y0 y1 ⟨e.val,1,3+5*a.val+e.val⟩ ∧
      Step 1 p1 y1 y2 ⟨0,a.val,0⟩ ∧
      Step 2 p2 y2 y3 ⟨1,0,6+2*b.val⟩ ∧
      Step 3 p3 y3 y4 ⟨b.val,0,0⟩) :
    a.val ≤ b.val ∧
    (a.val=1 → e.val=0) ∧
    y1+a.val = 8+b.val ∧ y2 = 16+2*b.val ∧
    (a.val=0 → b.val=0 → y0=4+9*e.val) ∧
    (b.val=0 → 12≤y4) := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have ha := a.isLt
  have hb := b.isLt
  have he := e.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  have ha_cases : a.val = 0 ∨ a.val = 1 := by omega
  have hb_cases : b.val = 0 ∨ b.val = 1 := by omega
  rcases ha_cases with ha0|ha1 <;> rcases hb_cases with hb0|hb1
  all_goals
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem cyclic_mono_constant (a : Block → Bit)
    (hm : ∀ j, (a j).val ≤ (a (nextBlock j)).val) :
    ∀ j, a j = a 0 := by
  have walk (n : Nat) : ∀ j : Block,
      (a j).val ≤ (a ⟨(j.val+n)%20, by omega⟩).val := by
    induction n with
    | zero =>
      intro j
      simpa only [Nat.add_zero,Nat.mod_eq_of_lt j.isLt] using Nat.le_refl (a j).val
    | succ n ih =>
      intro j
      have hh := hm ⟨(j.val+n)%20,by omega⟩
      have he : nextBlock ⟨(j.val+n)%20,by omega⟩ =
          (⟨(j.val+(n+1))%20,by omega⟩ : Block) := by
        apply Fin.ext
        dsimp [nextBlock]
        omega
      rw [he] at hh
      exact Nat.le_trans (ih j) hh
  intro j
  have hl : (a 0).val ≤ (a j).val := by
    simpa only [Fin.val_zero,Nat.zero_add,Nat.mod_eq_of_lt j.isLt] using walk j.val 0
  have hu := walk (20-j.val) j
  have he : (j.val+(20-j.val))%20 = 0 := by have := j.isLt; omega
  have hu' : (a j).val ≤ (a 0).val := by
    simpa only [he] using hu
  apply Fin.ext
  exact Nat.le_antisymm hu' hl

private theorem lifted_column_step (p q : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y) (liftEighty q)) (i : Time80) :
    Step i.val (p i) (y i) (y (next80 i)) (q i) := by
  have hi : i.val < 240 := by have := i.isLt; omega
  have hh := h ⟨i.val,hi⟩
  have hm : i.val%80 = i.val := Nat.mod_eq_of_lt i.isLt
  have ht : ((i.val+1)%240)%80 = (i.val+1)%80 := by omega
  simpa only [liftEighty,tick,next80,hm,ht] using hh

private theorem outer_at_blocks (a e : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (predecessorProfile a e))) (j : Block) :
    Step 0 (p (index j 0)) (y (index j 0)) (y (index j 1))
      ⟨(e j).val,1,3+5*(a j).val+(e j).val⟩ ∧
    Step 1 (p (index j 1)) (y (index j 1)) (y (index j 2))
      ⟨0,(a j).val,0⟩ ∧
    Step 2 (p (index j 2)) (y (index j 2)) (y (index j 3))
      ⟨1,0,6+2*(a (nextBlock j)).val⟩ ∧
    Step 3 (p (index j 3)) (y (index j 3)) (y (index (nextBlock j) 0))
      ⟨(a (nextBlock j)).val,0,0⟩ := by
  have hs := lifted_column_step p (predecessorProfile a e) y h
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero,predecessorProfile,block_index] using
      (step_phase _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,next_index_one,predecessorProfile,block_index] using
      (step_phase _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,next_index_two,predecessorProfile,block_index] using
      (step_phase _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,next_index_three,predecessorProfile,block_index] using
      (step_phase _ _ _ _ _).mp (hs (index j 3))

/-- Another incoming original column forces both innermost words constant.
The finite cyclic argument uses all twenty blocks, including 19-to-0. -/
theorem outer_link_forces_constant_words (a e : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (predecessorProfile a e))) :
    ((∀ j, a j=0) ∧ ∀ j, e j=1) ∨
    ((∀ j, a j=1) ∧ ∀ j, e j=0) := by
  have hc (j : Block) := outer_block_constraints (a j) (a (nextBlock j)) (e j)
    _ _ _ _ _ _ _ _ _ (outer_at_blocks a e p y h j)
  have ha := cyclic_mono_constant a (fun j => (hc j).1)
  have hbit : (a 0).val=0 ∨ (a 0).val=1 := by have := (a 0).isLt; omega
  rcases hbit with hz|ho
  · have haz (j : Block) : (a j).val=0 := by rw [ha j]; exact hz
    have he_next (j : Block) : e (nextBlock j)=1 := by
      have hu := (hc j).2.2.2.2.2 (haz (nextBlock j))
      have hv := (hc (nextBlock j)).2.2.2.2.1
        (haz (nextBlock j)) (haz (nextBlock (nextBlock j)))
      have he := (e (nextBlock j)).isLt
      apply Fin.ext
      dsimp only
      omega
    refine Or.inl ⟨?_,?_⟩
    · intro j
      apply Fin.ext
      exact haz j
    · intro j
      let prev : Block := ⟨(j.val+19)%20,by omega⟩
      have hp : nextBlock prev=j := by
        apply Fin.ext
        dsimp [nextBlock,prev]
        have := j.isLt
        omega
      simpa only [hp] using he_next prev
  · refine Or.inr ⟨?_,?_⟩
    · intro j
      apply Fin.ext
      rw [ha j]
      exact ho
    · intro j
      have hj : (a j).val=1 := by rw [ha j]; exact ho
      have he := (hc j).2.1 hj
      apply Fin.ext
      exact he

/-- Every two-column original period80 path into the fixed root has one of
the two literal four-phase innermost profiles and columns. This is a local
restriction; it does not assert closure under further incoming columns. -/
theorem two_column_root_stock (p q : Time80 → Port) (y x : Time80 → Nat)
    (hout : Link (liftEighty p) (liftEighty y) (liftEighty q))
    (hin : Link (liftEighty q) (liftEighty x) (fun i => rootPort i.val)) :
    (q = predecessorProfile (fun _ => 0) (fun _ => 1) ∧
      x = predecessorColumn (fun _ => 0)) ∨
    (q = predecessorProfile (fun _ => 1) (fun _ => 0) ∧
      x = predecessorColumn (fun _ => 1)) := by
  obtain ⟨a,e,rfl,rfl⟩ := (root_predecessor_eighty_iff q x).mp hin
  rcases outer_link_forces_constant_words a e p y hout with ⟨ha,he⟩|⟨ha,he⟩
  · have ha' : a = fun _ => 0 := funext ha
    have he' : e = fun _ => 1 := funext he
    apply Or.inl
    constructor
    · rw [ha',he']
    · rw [ha']
  · have ha' : a = fun _ => 1 := funext ha
    have he' : e = fun _ => 0 := funext he
    apply Or.inr
    constructor
    · rw [ha',he']
    · rw [ha']

#print axioms outer_link_forces_constant_words
#print axioms two_column_root_stock
end Rec0Rotation.CompactRootPredecessor
