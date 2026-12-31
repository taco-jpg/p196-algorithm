import CompactRootZeroFourthLayer
import Lean.PrivateName

/-! The next actual incoming Link in the h=0 A continuation.
It forces v=1,l=0,a=1 and reaches the existing secondProfile 0 b.
The accepted B constancy and generalized-root return are separate suppliers. -/
namespace Rec0Rotation.CompactRootZeroFifthLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootZeroFourthLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

macro "zeroFifthOriginalBlocks" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroFourthLayer
    `Rec0Rotation.CompactRootZeroFourthLayer.fourth_blocks))
macro "zeroFifthOriginalProfileIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroFourthLayer
    `Rec0Rotation.CompactRootZeroFourthLayer.fourth_profile_index))

private abbrev index := zeroFourthOriginalIndex
private abbrev block := zeroFourthOriginalBlock
private abbrev nextBlock := zeroFourthOriginalNextBlock
private abbrev next80 := zeroFourthOriginalNext80

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := zeroFourthOriginalPhaseIndex j r
private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := zeroFourthOriginalBlockIndex j r
private theorem next_zero (j : Block) :
    next80 (index j 0)=index j 1 := zeroFourthOriginalNextZero j
private theorem next_one (j : Block) :
    next80 (index j 1)=index j 2 := zeroFourthOriginalNextOne j
private theorem next_two (j : Block) :
    next80 (index j 2)=index j 3 := zeroFourthOriginalNextTwo j
private theorem next_three (j : Block) :
    next80 (index j 3)=index (nextBlock j) 0 := zeroFourthOriginalNextThree j

private theorem fourth_blocks (v l a : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (hl : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroFourthProfile v l a))) (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1))
      ⟨(l j).val,1,1+5*(v j).val+(l j).val⟩ ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2))
      ⟨1-(v j).val,0,0⟩ ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3))
      ⟨(a j).val,(v j).val,
        1+3*(v (nextBlock j)).val+(v j).val-(a j).val⟩ ∧
    Step 3 (p (index j 3)) (x (index j 3))
      (x (index (nextBlock j) 0)) ⟨1-(v (nextBlock j)).val,0,0⟩ :=
  zeroFifthOriginalBlocks v l a p x hl j

private theorem outer_constraints (v V l a : Bit)
    (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨l.val,1,1+5*v.val+l.val⟩)
    (h1 : Step 1 p1 x1 x2 ⟨1-v.val,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨a.val,v.val,1+3*V.val+v.val-a.val⟩) :
    v.val≤V.val ∧
    (v.val=0 → V.val=0 →
      a.val=0 ∧ x0=8+9*l.val ∧ x1=10 ∧ x2=1) ∧
    (v.val=1 → V.val=1 →
      l.val=0 ∧ a.val=1 ∧ x0=9 ∧ x1=6 ∧ x2=13) := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  have hV : V.val=0 ∨ V.val=1 := by have := V.isLt; omega
  have hl : l.val=0 ∨ l.val=1 := by have := l.isLt; omega
  have ha : a.val=0 ∨ a.val=1 := by have := a.isLt; omega
  rcases hv with hv|hv <;> rcases hV with hV|hV <;>
    rcases hl with hl|hl <;> rcases ha with ha|ha
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hv,hV,hl,ha]
      at h0 h1 h2 <;> (refine ⟨?_,?_,?_⟩ <;> omega)

private theorem zero_tail (p2 p3 : Port) (x3 x4 : Nat)
    (h2 : Step 2 p2 1 x3 ⟨0,0,1⟩)
    (h3 : Step 3 p3 x3 x4 ⟨1,0,0⟩) : x4≤3 ∨ x4=9 := by
  rcases p2 with ⟨l2,h2',d2⟩
  rcases p3 with ⟨l3,h3',d3⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h2 h3 <;> omega

private theorem further_words (v l a : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (hl : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroFourthProfile v l a))) :
    (∀ j, v j=1 ∧ l j=0 ∧ a j=1) ∧
      ∀ j, x (index j 0)=9 := by
  have hs := fourth_blocks v l a p x hl
  have ho (j : Block) := outer_constraints
    (v j) (v (nextBlock j)) (l j) (a j)
    _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
  have hc : ∀ j, v j=v 0 :=
    zeroFourthOriginalCyclicMono v (fun j => (ho j).1)
  have hb : (v 0).val=0 ∨ (v 0).val=1 := by have := (v 0).isLt; omega
  rcases hb with hz|ho'
  · have hv (j : Block) : (v j).val=0 := by rw [hc j]; exact hz
    have h0 := (ho 0).2.1 (hv _) (hv _)
    have hn := (ho (nextBlock 0)).2.1 (hv _) (hv _)
    have h2 : Step 2 (p (index 0 2)) 1 (x (index 0 3)) ⟨0,0,1⟩ := by
      simpa only [hv 0,hv (nextBlock 0),h0.1,h0.2.2.2,
        Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using (hs 0).2.2.1
    have h3 : Step 3 (p (index 0 3)) (x (index 0 3))
        (x (index (nextBlock 0) 0)) ⟨1,0,0⟩ := by
      simpa only [hv (nextBlock 0),Nat.sub_zero] using (hs 0).2.2.2
    have ht := zero_tail _ _ _ _ h2 h3
    have hbit := (l (nextBlock 0)).isLt
    omega
  · have hv (j : Block) : (v j).val=1 := by rw [hc j]; exact ho'
    have hh (j : Block) := (ho j).2.2 (hv _) (hv _)
    constructor
    · intro j
      refine ⟨?_,?_,?_⟩
      · apply Fin.ext
        exact hv j
      · apply Fin.ext
        exact (hh j).1
      · apply Fin.ext
        exact (hh j).2.1
    · intro j
      exact (hh j).2.2.1

def zeroMergeColumn (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 9
  | 1 => 6
  | 2 => 13
  | _ => 4

private theorem merge_steps (b : Bit) :
    Step 0 ⟨0,1,9⟩ 9 6 ⟨0,1,6⟩ ∧
    Step 1 ⟨1,0,0⟩ 6 13 ⟨0,0,0⟩ ∧
    Step 2 ⟨b.val,1,1-b.val⟩ 13 4 ⟨1,1,4⟩ ∧
    Step 3 ⟨1,0,0⟩ 4 9 ⟨0,0,0⟩ := by
  have hb := b.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] <;> omega

private theorem merge_four_iff (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨0,1,6⟩ ∧ Step 1 p1 x1 x2 ⟨0,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,1,4⟩ ∧ Step 3 p3 x3 9 ⟨0,0,0⟩) ↔
    ∃ b : Bit, x0=9 ∧ x1=6 ∧ x2=13 ∧ x3=4 ∧
      p0=⟨0,1,9⟩ ∧ p1=⟨1,0,0⟩ ∧
      p2=⟨b.val,1,1-b.val⟩ ∧ p3=⟨1,0,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    let b : Bit := ⟨l2,by omega⟩
    refine ⟨b,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      (try dsimp only [b]) <;>
        first | omega | (congr 1 <;> (try dsimp only [b]) <;> omega)
  · rintro ⟨b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact merge_steps b

private theorem fourth_profile_index (v l a : Block → Bit)
    (j : Block) (r : Fin 4) :
    zeroFourthProfile v l a (index j r) =
      match r.val with
      | 0 => ⟨(l j).val,1,1+5*(v j).val+(l j).val⟩
      | 1 => ⟨1-(v j).val,0,0⟩
      | 2 => ⟨(a j).val,(v j).val,
          1+3*(v (nextBlock j)).val+(v j).val-(a j).val⟩
      | _ => ⟨1-(v (nextBlock j)).val,0,0⟩ :=
  zeroFifthOriginalProfileIndex v l a j r

private theorem merge_column_index (j : Block) (r : Fin 4) :
    zeroMergeColumn (index j r) =
      match r.val with | 0 => 9 | 1 => 6 | 2 => 13 | _ => 4 := by
  simp only [zeroMergeColumn,phase_index]

private theorem second_zero_index (b : Block → Bit) (j : Block) (r : Fin 4) :
    secondProfile (fun _ => 0) b (index j r) =
      match r.val with
      | 0 => ⟨0,1,9⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨(b j).val,1,1-(b j).val⟩
      | _ => ⟨1,0,0⟩ := by
  unfold secondProfile
  change (match (index j r).val%4 with
    | 0 => (⟨0,1,9⟩ : Port)
    | 1 => ⟨1,0,0⟩
    | 2 => ⟨(b (block (index j r))).val,1,
        1-(b (block (index j r))).val⟩
    | _ => ⟨1,0,0⟩) = _
  rw [phase_index,block_index]

private theorem merge_link (b : Block → Bit) :
    Link (liftEighty (secondProfile (fun _ => 0) b))
      (liftEighty zeroMergeColumn)
      (liftEighty (zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1))) := by
  have all80 (i : Time80) :
      Step i.val (secondProfile (fun _ => 0) b i) (zeroMergeColumn i)
        (zeroMergeColumn (next80 i))
        (zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1) i) := by
    let j := block i
    have hs := merge_steps (b j)
    have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
    rcases hc with hc|hc|hc|hc
    · have hi : i=index j 0 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+0
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa [phase_index,next_zero,merge_column_index,second_zero_index,
        fourth_profile_index] using hs.1
    · have hi : i=index j 1 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+1
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa [phase_index,next_one,merge_column_index,second_zero_index,
        fourth_profile_index] using hs.2.1
    · have hi : i=index j 2 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+2
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa [phase_index,next_two,merge_column_index,second_zero_index,
        fourth_profile_index] using hs.2.2.1
    · have hi : i=index j 3 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+3
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa [phase_index,next_three,merge_column_index,second_zero_index,
        fourth_profile_index] using hs.2.2.2
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have hh := all80 j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  have hn (i : Time80) :
      next80 i = (⟨(i.val+1)%80,by omega⟩ : Time80) := rfl
  simpa only [j,liftEighty,tick,hn,
    Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht] using hh

/-- Complete parametrization of another SAME original incoming Link.
Its outer profile is exactly the existing secondProfile 0 b. -/
theorem zero_fifth_incoming_iff (v l a : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroFourthProfile v l a)) ↔
    (∀ j, v j=1 ∧ l j=0 ∧ a j=1) ∧
      ∃ b : Block → Bit,
        p=secondProfile (fun _ => 0) b ∧ x=zeroMergeColumn := by
  constructor
  · intro h
    have hw := further_words v l a p x h
    have hv : v=(fun _ => 1) := funext (fun j => (hw.1 j).1)
    have hl : l=(fun _ => 0) := funext (fun j => (hw.1 j).2.1)
    have ha : a=(fun _ => 1) := funext (fun j => (hw.1 j).2.2)
    subst v
    subst l
    subst a
    have hs := fourth_blocks (fun _ => 1) (fun _ => 0) (fun _ => 1) p x h
    have hj (j : Block) :
        ∃ b : Bit, x (index j 0)=9 ∧ x (index j 1)=6 ∧
          x (index j 2)=13 ∧ x (index j 3)=4 ∧
          p (index j 0)=⟨0,1,9⟩ ∧ p (index j 1)=⟨1,0,0⟩ ∧
          p (index j 2)=⟨b.val,1,1-b.val⟩ ∧ p (index j 3)=⟨1,0,0⟩ := by
      apply (merge_four_iff _ _ _ _ _ _ _ _).mp
      simpa only [hw.2 (nextBlock j)] using hs j
    let b : Block → Bit := fun j => Classical.choose (hj j)
    have hf (j : Block) := Classical.choose_spec (hj j)
    refine ⟨hw.1,b,?_,?_⟩
    · apply zeroFourthOriginalExt
      · intro j
        change p (index j 0)=secondProfile (fun _ => 0) b (index j 0)
        simpa only [second_zero_index] using (hf j).2.2.2.2.1
      · intro j
        change p (index j 1)=secondProfile (fun _ => 0) b (index j 1)
        simpa only [second_zero_index] using (hf j).2.2.2.2.2.1
      · intro j
        change p (index j 2)=secondProfile (fun _ => 0) b (index j 2)
        simpa only [second_zero_index] using (hf j).2.2.2.2.2.2.1
      · intro j
        change p (index j 3)=secondProfile (fun _ => 0) b (index j 3)
        simpa only [second_zero_index] using (hf j).2.2.2.2.2.2.2
    · apply zeroFourthOriginalExt
      · intro j
        change x (index j 0)=zeroMergeColumn (index j 0)
        simpa only [merge_column_index] using (hf j).1
      · intro j
        change x (index j 1)=zeroMergeColumn (index j 1)
        simpa only [merge_column_index] using (hf j).2.1
      · intro j
        change x (index j 2)=zeroMergeColumn (index j 2)
        simpa only [merge_column_index] using (hf j).2.2.1
      · intro j
        change x (index j 3)=zeroMergeColumn (index j 3)
        simpa only [merge_column_index] using (hf j).2.2.2.1
  · rintro ⟨hw,b,rfl,rfl⟩
    have hv : v=(fun _ => 1) := funext (fun j => (hw j).1)
    have hl : l=(fun _ => 0) := funext (fun j => (hw j).2.1)
    have ha : a=(fun _ => 1) := funext (fun j => (hw j).2.2)
    rw [hv,hl,ha]
    exact merge_link b

/-- Every b realizes the exact merged interface and the original inverse.
No donor or terminal-center premise is inserted. -/
theorem zero_fifth_extension (b : Block → Bit) :
    Link (liftEighty (secondProfile (fun _ => 0) b))
      (liftEighty zeroMergeColumn)
      (liftEighty (zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1))) ∧
    rebuild (liftEighty (secondProfile (fun _ => 0) b))
      (liftEighty (zeroFourthProfile (fun _ => 1) (fun _ => 0) (fun _ => 1))) =
        liftEighty zeroMergeColumn := by
  have h := merge_link b
  exact ⟨h,rebuild_eq _ _ _ h⟩

#print axioms zero_fifth_incoming_iff
#print axioms zero_fifth_extension
end Rec0Rotation.CompactRootZeroFifthLayer
