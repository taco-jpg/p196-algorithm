import CompactRootThirdLayer
import Lean.PrivateName

/-! Complete next-column construction for c=1, followed by the exact
constraint imposed by one further original incoming column. -/
namespace Rec0Rotation.CompactRootOneThirdLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "oneThirdPriorBlocks" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootThirdLayer
    `Rec0Rotation.CompactRootThirdLayer.at_blocks))
macro "oneThirdPriorStart" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootThirdLayer
    `Rec0Rotation.CompactRootThirdLayer.start_constraints))
macro "oneThirdPriorProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootThirdLayer
    `Rec0Rotation.CompactRootThirdLayer.profile_index))
macro "oneThirdPriorExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

def oneThirdColumn (d : Block → Bit) (i : Time80) : Nat :=
  let j := block i
  match i.val%4 with
  | 0 => 2+5*(d j).val
  | 1 => 12+5*(d j).val
  | 2 => 5+9*(d j).val
  | _ => 10+3*(d (nextBlock j)).val

def oneThirdProfile (d e l : Block → Bit) (i : Time80) : Port :=
  let j := block i
  match i.val%4 with
  | 0 => ⟨(e j).val,0,2+5*(d j).val+(e j).val⟩
  | 1 => ⟨1-(d j).val,1,0⟩
  | 2 => ⟨(l j).val,(d j).val,
      5+3*(d (nextBlock j)).val+(d j).val-(l j).val⟩
  | _ => ⟨1-(d (nextBlock j)).val,1,0⟩

private theorem scalar_steps (d b e l : Bit) :
    Step 0 ⟨e.val,0,2+5*d.val+e.val⟩ (2+5*d.val) (12+5*d.val) ⟨0,1,9⟩ ∧
    Step 1 ⟨1-d.val,1,0⟩ (12+5*d.val) (5+9*d.val) ⟨1,0,0⟩ ∧
    Step 2 ⟨l.val,d.val,5+3*b.val+d.val-l.val⟩
      (5+9*d.val) (10+3*b.val) ⟨d.val,1,6-d.val⟩ ∧
    Step 3 ⟨1-b.val,1,0⟩ (10+3*b.val) (2+5*b.val) ⟨1,1,0⟩ := by
  have hd := d.isLt
  have hb := b.isLt
  have he := e.isLt
  have hl := l.isLt
  have hdCases : d.val=0 ∨ d.val=1 := by omega
  have hbCases : b.val=0 ∨ b.val=1 := by omega
  rcases hdCases with hdCase|hdCase <;> rcases hbCases with hbCase|hbCase
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hdCase,hbCase] <;> omega

/-- Complete local equations, with the next block's actual first value.
The two current low carries remain independent of the d word. -/
theorem branch_one_third_four_steps_iff (d b : Bit)
    (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨0,1,9⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨d.val,1,6-d.val⟩ ∧
      Step 3 p3 x3 (2+5*b.val) ⟨1,1,0⟩) ↔
    ∃ e l : Bit,
      x0=2+5*d.val ∧ x1=12+5*d.val ∧ x2=5+9*d.val ∧ x3=10+3*b.val ∧
      p0=⟨e.val,0,2+5*d.val+e.val⟩ ∧ p1=⟨1-d.val,1,0⟩ ∧
      p2=⟨l.val,d.val,5+3*b.val+d.val-l.val⟩ ∧ p3=⟨1-b.val,1,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    have hd := d.isLt
    have hb := b.isLt
    have hdCases : d.val=0 ∨ d.val=1 := by omega
    have hbCases : b.val=0 ∨ b.val=1 := by omega
    rcases hdCases with hdCase|hdCase <;> rcases hbCases with hbCase|hbCase
    all_goals
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hdCase,hbCase] at hs
      refine ⟨⟨l0,by omega⟩,⟨l2,by omega⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first
        | (simp only [hdCase,hbCase] <;> omega)
        | (congr 1 <;> (try dsimp only) <;> simp only [hdCase,hbCase] <;> omega)
  · rintro ⟨e,l,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact scalar_steps d b e l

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

private theorem target_profile_index (d : Block → Bit) (j : Block) (r : Fin 4) :
    secondProfile (fun _ => 1) d (index j r) =
      match r.val with
      | 0 => ⟨0,1,9⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨(d j).val,1,6-(d j).val⟩
      | _ => ⟨1,1,0⟩ := by
  exact oneThirdPriorProfile (fun _ => 1) d j r

private theorem all_steps (d e l : Block → Bit) :
    ∀ i, Step i.val (oneThirdProfile d e l i) (oneThirdColumn d i)
      (oneThirdColumn d (next80 i)) (secondProfile (fun _ => 1) d i) := by
  intro i
  let j := block i
  have hs := scalar_steps (d j) (d (nextBlock j)) (e j) (l j)
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  · have hi : i=index j 0 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (phase_step _ _ _ _ _).mpr
    simpa only [phase_index,block_index,next_index_zero,oneThirdProfile,
      oneThirdColumn,target_profile_index] using hs.1
  · have hi : i=index j 1 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (phase_step _ _ _ _ _).mpr
    simpa only [phase_index,block_index,next_index_one,oneThirdProfile,
      oneThirdColumn,target_profile_index] using hs.2.1
  · have hi : i=index j 2 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (phase_step _ _ _ _ _).mpr
    simpa only [phase_index,block_index,next_index_two,oneThirdProfile,
      oneThirdColumn,target_profile_index] using hs.2.2.1
  · have hi : i=index j 3 := by apply Fin.ext; dsimp [index,j,block]; omega
    rw [hi]
    apply (phase_step _ _ _ _ _).mpr
    simpa only [phase_index,block_index,next_index_three,oneThirdProfile,
      oneThirdColumn,target_profile_index] using hs.2.2.2

private theorem outer_link (d e l : Block → Bit) :
    Link (liftEighty (oneThirdProfile d e l)) (liftEighty (oneThirdColumn d))
      (liftEighty (secondProfile (fun _ => 1) d)) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have h := all_steps d e l j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht]
    using h

/-- Exact global incoming-column parametrization for c=1. The d word is
arbitrary at this depth, and all three words retain their cyclic20 seam. -/
theorem branch_one_third_incoming_iff (d : Block → Bit)
    (p : Time80 → Port) (z : Time80 → Nat) :
    Link (liftEighty p) (liftEighty z)
      (liftEighty (secondProfile (fun _ => 1) d)) ↔
    ∃ e l : Block → Bit, p=oneThirdProfile d e l ∧ z=oneThirdColumn d := by
  constructor
  · intro h
    have hs (j : Block) :
        Step 0 (p (index j 0)) (z (index j 0)) (z (index j 1)) ⟨0,1,9⟩ ∧
        Step 1 (p (index j 1)) (z (index j 1)) (z (index j 2)) ⟨1,0,0⟩ ∧
        Step 2 (p (index j 2)) (z (index j 2)) (z (index j 3))
          ⟨(d j).val,1,6-(d j).val⟩ ∧
        Step 3 (p (index j 3)) (z (index j 3))
          (z (index (nextBlock j) 0)) ⟨1,1,0⟩ := by
      exact oneThirdPriorBlocks (fun _ => 1) d p z h j
    have hstart (j : Block) : z (index j 0)=2+5*(d j).val := by
      have hh := oneThirdPriorStart (1 : Bit) (d j)
        _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
      have hd := (d j).isLt
      omega
    let e : Block → Bit := fun j =>
      ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
    let l : Block → Bit := fun j =>
      ⟨(p (index j 2)).lo,by have hh := (hs j).2.2.1.1.1; omega⟩
    have hf (j : Block) :
        p (index j 0)=⟨(e j).val,0,2+5*(d j).val+(e j).val⟩ ∧
        p (index j 1)=⟨1-(d j).val,1,0⟩ ∧
        p (index j 2)=⟨(l j).val,(d j).val,
          5+3*(d (nextBlock j)).val+(d j).val-(l j).val⟩ ∧
        p (index j 3)=⟨1-(d (nextBlock j)).val,1,0⟩ ∧
        z (index j 0)=2+5*(d j).val ∧ z (index j 1)=12+5*(d j).val ∧
        z (index j 2)=5+9*(d j).val ∧
        z (index j 3)=10+3*(d (nextBlock j)).val := by
      have h3 : Step 3 (p (index j 3)) (z (index j 3))
          (2+5*(d (nextBlock j)).val) ⟨1,1,0⟩ := by
        simpa only [hstart (nextBlock j)] using (hs j).2.2.2
      obtain ⟨b,k,hx0,hx1,hx2,hx3,hp0,hp1,hp2,hp3⟩ :=
        (branch_one_third_four_steps_iff (d j) (d (nextBlock j))
          _ _ _ _ _ _ _ _).mp ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1,h3⟩
      have hb : b=e j := by
        apply Fin.ext
        change b.val=(p (index j 0)).lo
        exact (congrArg Port.lo hp0).symm
      have hk : k=l j := by
        apply Fin.ext
        change k.val=(p (index j 2)).lo
        exact (congrArg Port.lo hp2).symm
      subst b
      subst k
      exact ⟨hp0,hp1,hp2,hp3,hx0,hx1,hx2,hx3⟩
    refine ⟨e,l,?_,?_⟩
    · apply oneThirdPriorExt
      · intro j
        change p (index j 0)=oneThirdProfile d e l (index j 0)
        simpa only [oneThirdProfile,phase_index,block_index] using (hf j).1
      · intro j
        change p (index j 1)=oneThirdProfile d e l (index j 1)
        simpa only [oneThirdProfile,phase_index,block_index] using (hf j).2.1
      · intro j
        change p (index j 2)=oneThirdProfile d e l (index j 2)
        simpa only [oneThirdProfile,phase_index,block_index] using (hf j).2.2.1
      · intro j
        change p (index j 3)=oneThirdProfile d e l (index j 3)
        simpa only [oneThirdProfile,phase_index,block_index] using (hf j).2.2.2.1
    · apply oneThirdPriorExt
      · intro j
        change z (index j 0)=oneThirdColumn d (index j 0)
        simpa only [oneThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.1
      · intro j
        change z (index j 1)=oneThirdColumn d (index j 1)
        simpa only [oneThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.2.1
      · intro j
        change z (index j 2)=oneThirdColumn d (index j 2)
        simpa only [oneThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.2.2.1
      · intro j
        change z (index j 3)=oneThirdColumn d (index j 3)
        simpa only [oneThirdColumn,phase_index,block_index] using (hf j).2.2.2.2.2.2.2
  · rintro ⟨e,l,rfl,rfl⟩
    exact outer_link d e l

/-- Three original Links into the fixed root for every d,e,l. The inverse
uses the exact new outer Link, rather than a separately reconstructed row. -/
theorem branch_one_third_construct (d e l : Block → Bit) :
    Link (liftEighty (oneThirdProfile d e l)) (liftEighty (oneThirdColumn d))
      (liftEighty (secondProfile (fun _ => 1) d)) ∧
    Link (liftEighty (secondProfile (fun _ => 1) d))
      (liftEighty (secondColumn (fun _ => 1))) (liftEighty branchOneInner) ∧
    Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
      (fun i => Rec0Rotation.CompactFixedRootCenter.rootPort i.val) ∧
    rebuild (liftEighty (oneThirdProfile d e l))
      (liftEighty (secondProfile (fun _ => 1) d)) = liftEighty (oneThirdColumn d) := by
  have h := outer_link d e l
  have hi := branch_one_two_links (fun _ => 1) d
  exact ⟨h,hi.1,hi.2.1,rebuild_eq _ _ _ h⟩

private theorem fourth_start_constraints (d b e l : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (hs :
      Step 0 p0 x0 x1 ⟨e.val,0,2+5*d.val+e.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1-d.val,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨l.val,d.val,5+3*b.val+d.val-l.val⟩) :
    b=d ∧ l=d ∧ (d.val=0 → e.val=1) ∧
    (d.val=0 → x0=9) ∧ (d.val=1 → x0=1+9*e.val) := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  have hd := d.isLt
  have hb := b.isLt
  have he := e.isLt
  have hl := l.isLt
  have hdCases : d.val=0 ∨ d.val=1 := by omega
  have hbCases : b.val=0 ∨ b.val=1 := by omega
  have heCases : e.val=0 ∨ e.val=1 := by omega
  have hlCases : l.val=0 ∨ l.val=1 := by omega
  rcases hdCases with hdCase|hdCase <;> rcases hbCases with hbCase|hbCase <;>
    rcases heCases with heCase|heCase <;> rcases hlCases with hlCase|hlCase
  all_goals simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,
    hdCase,hbCase,heCase,hlCase] at hs
  all_goals refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | (apply Fin.ext; simp only [hdCase,hbCase,heCase,hlCase] <;> omega)
    | (simp only [hdCase,hbCase,heCase,hlCase] <;> omega)

private theorem fourth_one_exit (e : Bit) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 x4 : Nat)
    (hs :
      Step 0 p0 x0 x1 ⟨e.val,0,7+e.val⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,1,8⟩ ∧
      Step 3 p3 x3 x4 ⟨0,1,0⟩) :
    x4=9 ∨ x4=15 ∨ x4=16 ∨ x4=17 ∨ x4=18 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have he := e.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  omega

private theorem fourth_at_blocks (d e l : Block → Bit)
    (p : Time80 → Port) (w : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty w) (liftEighty (oneThirdProfile d e l)))
    (j : Block) :
    Step 0 (p (index j 0)) (w (index j 0)) (w (index j 1))
      ⟨(e j).val,0,2+5*(d j).val+(e j).val⟩ ∧
    Step 1 (p (index j 1)) (w (index j 1)) (w (index j 2))
      ⟨1-(d j).val,1,0⟩ ∧
    Step 2 (p (index j 2)) (w (index j 2)) (w (index j 3))
      ⟨(l j).val,(d j).val,5+3*(d (nextBlock j)).val+(d j).val-(l j).val⟩ ∧
    Step 3 (p (index j 3)) (w (index j 3)) (w (index (nextBlock j) 0))
      ⟨1-(d (nextBlock j)).val,1,0⟩ := by
  have hs (i : Time80) :
      Step i.val (p i) (w i) (w (next80 i)) (oneThirdProfile d e l i) := by
    have hi : i.val<240 := by have := i.isLt; omega
    have hh := h ⟨i.val,hi⟩
    have hm : i.val%80=i.val := Nat.mod_eq_of_lt i.isLt
    have ht : ((i.val+1)%240)%80=(i.val+1)%80 := by omega
    simpa only [liftEighty,tick,next80,hm,ht] using hh
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero,oneThirdProfile,block_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,next_index_one,oneThirdProfile,block_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,next_index_two,oneThirdProfile,block_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,next_index_three,oneThirdProfile,block_index] using
      (phase_step _ _ _ _ _).mp (hs (index j 3))

/-- The next incoming original column forces d=0 and the two low-carry
words e=1,l=0. It does not assert that the resulting profile is terminal. -/
theorem fourth_link_forces_zero_word (d e l : Block → Bit)
    (p : Time80 → Port) (w : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty w) (liftEighty (oneThirdProfile d e l))) :
    ∀ j, d j=0 ∧ e j=1 ∧ l j=0 := by
  have hs (j : Block) := fourth_at_blocks d e l p w h j
  have hc (j : Block) := fourth_start_constraints
    (d j) (d (nextBlock j)) (e j) (l j) _ _ _ _ _ _ _
    ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
  have hz (j : Block) : d j=0 := by
    have hd := (d j).isLt
    by_cases hn : d j=0
    · exact hn
    · apply False.elim
      have ho : d j=1 := by
        apply Fin.ext
        have hn' : (d j).val≠0 := by
          intro he
          exact hn (Fin.ext he)
        omega
      have hnext : d (nextBlock j)=1 := (hc j).1.trans ho
      have hl : l j=1 := (hc j).2.1.trans ho
      have hlocal :
          Step 0 (p (index j 0)) (w (index j 0)) (w (index j 1))
            ⟨(e j).val,0,7+(e j).val⟩ ∧
          Step 1 (p (index j 1)) (w (index j 1)) (w (index j 2)) ⟨0,1,0⟩ ∧
          Step 2 (p (index j 2)) (w (index j 2)) (w (index j 3)) ⟨1,1,8⟩ ∧
          Step 3 (p (index j 3)) (w (index j 3))
            (w (index (nextBlock j) 0)) ⟨0,1,0⟩ := by
        simpa only [ho,hnext,hl] using hs j
      have he := fourth_one_exit (e j) _ _ _ _ _ _ _ _ _ hlocal
      have hx := (hc (nextBlock j)).2.2.2.2 (congrArg Fin.val hnext)
      have hb := (e (nextBlock j)).isLt
      omega
  intro j
  have he := (hc j).2.2.1 (congrArg Fin.val (hz j))
  have hl := (hc j).2.1
  refine ⟨hz j,?_,?_⟩
  · apply Fin.ext
    exact he
  · exact hl.trans (hz j)

/-- A still-extendible fourth layer after the forced zero-word choice. -/
def fourthColumn (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 9
  | 1 => 12
  | 2 => 5
  | _ => 14

def fourthProfile (v : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨(v (block i)).val,0,9-(v (block i)).val⟩
  | _ => ⟨0,1,0⟩

private theorem fourth_scalar_steps (v : Bit) :
    Step 0 ⟨1,0,0⟩ 9 12 ⟨1,0,3⟩ ∧
    Step 1 ⟨0,1,0⟩ 12 5 ⟨1,1,0⟩ ∧
    Step 2 ⟨v.val,0,9-v.val⟩ 5 14 ⟨0,0,5⟩ ∧
    Step 3 ⟨0,1,0⟩ 14 9 ⟨1,1,0⟩ := by
  have hv := v.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  omega

private theorem fourth_steps (v : Block → Bit) :
    ∀ i, Step i.val (fourthProfile v i) (fourthColumn i)
      (fourthColumn (next80 i)) (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0) i) := by
  intro i
  have hs := fourth_scalar_steps (v (block i))
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (phase_step _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc
  · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
    simpa only [fourthProfile,fourthColumn,oneThirdProfile,hc,hn] using hs.1
  · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
    simpa only [fourthProfile,fourthColumn,oneThirdProfile,hc,hn] using hs.2.1
  · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
    simpa only [fourthProfile,fourthColumn,oneThirdProfile,hc,hn] using hs.2.2.1
  · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
    simpa only [fourthProfile,fourthColumn,oneThirdProfile,hc,hn] using hs.2.2.2

/-- Every v supplies the next actual Link into the forced third profile.
Together with branch_one_third_construct at d=0,e=1,l=0 this is a complete
four-Link path into the fixed root, with no donor identification. -/
theorem fourth_link_construct (v : Block → Bit) :
    Link (liftEighty (fourthProfile v)) (liftEighty fourthColumn)
      (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) ∧
    rebuild (liftEighty (fourthProfile v))
      (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) =
        liftEighty fourthColumn := by
  have h : Link (liftEighty (fourthProfile v)) (liftEighty fourthColumn)
      (liftEighty (oneThirdProfile (fun _ => 0) (fun _ => 1) (fun _ => 0))) := by
    intro i
    let j : Time80 := ⟨i.val%80,by omega⟩
    have hs := fourth_steps v j
    have h4 : (i.val%80)%4=i.val%4 := by omega
    have h2 : (i.val%80)%2=i.val%2 := by omega
    have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
    simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht]
      using hs
  exact ⟨h,rebuild_eq _ _ _ h⟩

#print axioms branch_one_third_four_steps_iff
#print axioms branch_one_third_incoming_iff
#print axioms branch_one_third_construct
#print axioms fourth_link_forces_zero_word
#print axioms fourth_link_construct
end Rec0Rotation.CompactRootOneThirdLayer
