import CompactVariableRoot
import CompactRootPredecessor
import Lean.PrivateName

/-! One further original Link outside the parameterized root family.
All words retain the twenty-block cyclic seam. The fixed-root conclusions
reuse CompactRootPredecessor; the zero-root construction is an intermediate
profile and does not assert a donor match or a decimal witness. -/
namespace Rec0Rotation.CompactVariableRootExtraLink
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactVariableRoot
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

macro "extraVariableBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactVariableRoot
    `Rec0Rotation.CompactVariableRoot.block))
macro "extraOriginalIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.index))
macro "extraOriginalPhaseIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.phase_index))
macro "extraOriginalBlockIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.block_index))
macro "extraOriginalNextZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_zero))
macro "extraOriginalNextOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_one))
macro "extraOriginalNextTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_two))
macro "extraOriginalNextThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.next_index_three))
macro "extraOriginalPhaseStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "extraOriginalLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))
macro "extraOriginalCyclicMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.cyclic_mono_constant))

private abbrev blockAt (j : Block) (r : Fin 4) : Time80 :=
  extraOriginalIndex j r

private def prevBlock (j : Block) : Block := ⟨(j.val+19)%20,by omega⟩

private theorem next_prev (j : Block) : nextBlock (prevBlock j)=j := by
  apply Fin.ext
  dsimp [nextBlock,prevBlock]
  have := j.isLt
  omega

private theorem scalar_constraints
    (f g a A b e : Bit) (p0 p1 p2 p3 : Port)
    (y0 y1 y2 y3 y4 : Nat)
    (hs :
      Step 0 p0 y0 y1 ⟨e.val,f.val,4+5*a.val-f.val+e.val⟩ ∧
      Step 1 p1 y1 y2 ⟨0,a.val,0⟩ ∧
      Step 2 p2 y2 y3 ⟨1,0,tailCoefficient g A b⟩ ∧
      Step 3 p3 y3 y4 ⟨tailLow g A,tailHigh g A b,0⟩) :
    a.val≤A.val ∧
    (a.val=0 → A.val=0 → y0=1+3*g.val+9*e.val) ∧
    (a.val=1 → A.val=1 → g.val≤f.val) ∧
    (a.val=1 → A.val=1 → g.val=0 → b.val=1) ∧
    (a.val=1 → A.val=1 → g.val=0 → y0=9*e.val) := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have hf := f.isLt
  have hg := g.isLt
  have ha := a.isLt
  have hA := A.isLt
  have hb := b.isLt
  have he := e.isLt
  by_cases hgz : g.val=0 <;> by_cases hAz : A.val=0 <;>
    by_cases hbz : b.val=0
  all_goals
    simp [tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,hgz,hAz,
      if_true,if_false,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs <;>
      (refine ⟨?_,?_,?_,?_,?_⟩ <;>
        first | omega | (
          have hfc : f.val=0 ∨ f.val=1 := by omega
          have hac : a.val=0 ∨ a.val=1 := by omega
          have hec : e.val=0 ∨ e.val=1 := by omega
          rcases hfc with hf0|hf1 <;> rcases hac with ha0|ha1 <;>
            rcases hec with he0|he1 <;> omega))

private theorem zero_tail_bound (p2 p3 : Port) (y2 y3 y4 : Nat)
    (h2 : Step 2 p2 y2 y3 ⟨1,0,1⟩)
    (h3 : Step 3 p3 y3 y4 ⟨1,0,0⟩) :
    y4≤3 ∨ y4=9 := by
  rcases p2 with ⟨l2,h2',d2⟩
  rcases p3 with ⟨l3,h3',d3⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h2 h3 <;> omega

private theorem odd_positive (p : Port) (x y : Nat)
    (h : Step 3 p x y ⟨0,1,0⟩) : 0<y := by
  rcases p with ⟨l,h',d⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h <;> omega

private theorem at_blocks (f a b e : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (outerProfile f a b e))) (j : Block) :
    Step 0 (p (blockAt j 0)) (y (blockAt j 0)) (y (blockAt j 1))
      ⟨(e j).val,(f j).val,4+5*(a j).val-(f j).val+(e j).val⟩ ∧
    Step 1 (p (blockAt j 1)) (y (blockAt j 1)) (y (blockAt j 2))
      ⟨0,(a j).val,0⟩ ∧
    Step 2 (p (blockAt j 2)) (y (blockAt j 2)) (y (blockAt j 3))
      ⟨1,0,tailCoefficient (f (nextBlock j)) (a (nextBlock j)) (b j)⟩ ∧
    Step 3 (p (blockAt j 3)) (y (blockAt j 3)) (y (blockAt (nextBlock j) 0))
      ⟨tailLow (f (nextBlock j)) (a (nextBlock j)),
        tailHigh (f (nextBlock j)) (a (nextBlock j)) (b j),0⟩ := by
  have hs := extraOriginalLiftedStep p (outerProfile f a b e) y h
  have hb (r : Fin 4) : extraVariableBlock (extraOriginalIndex j r)=j :=
    extraOriginalBlockIndex j r
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [blockAt,extraOriginalPhaseIndex,extraOriginalNextZero,outerProfile,hb]
      using (extraOriginalPhaseStep _ _ _ _ _).mp (hs (extraOriginalIndex j 0))
  · simpa only [blockAt,extraOriginalPhaseIndex,extraOriginalNextOne,outerProfile,hb]
      using (extraOriginalPhaseStep _ _ _ _ _).mp (hs (extraOriginalIndex j 1))
  · simpa only [blockAt,extraOriginalPhaseIndex,extraOriginalNextTwo,outerProfile,hb]
      using (extraOriginalPhaseStep _ _ _ _ _).mp (hs (extraOriginalIndex j 2))
  · simpa only [blockAt,extraOriginalPhaseIndex,extraOriginalNextThree,outerProfile,hb]
      using (extraOriginalPhaseStep _ _ _ _ _).mp (hs (extraOriginalIndex j 3))

private theorem block_constraints (f a b e : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (outerProfile f a b e))) (j : Block) :
    (a j).val≤(a (nextBlock j)).val ∧
    ((a j).val=0 → (a (nextBlock j)).val=0 →
      y (blockAt j 0)=1+3*(f (nextBlock j)).val+9*(e j).val) ∧
    ((a j).val=1 → (a (nextBlock j)).val=1 →
      (f (nextBlock j)).val≤(f j).val) ∧
    ((a j).val=1 → (a (nextBlock j)).val=1 →
      (f (nextBlock j)).val=0 → (b j).val=1) ∧
    ((a j).val=1 → (a (nextBlock j)).val=1 →
      (f (nextBlock j)).val=0 → y (blockAt j 0)=9*(e j).val) :=
  scalar_constraints (f j) (f (nextBlock j)) (a j) (a (nextBlock j))
    (b j) (e j) _ _ _ _ _ _ _ _ _ (at_blocks f a b e p y h j)

private theorem antitone_constant (f : Block → Bit)
    (hm : ∀ j, (f (nextBlock j)).val≤(f j).val) :
    ∀ j, f j=f 0 := by
  let z : Block → Bit := fun j => ⟨1-(f j).val,by omega⟩
  have hz : ∀ j, (z j).val≤(z (nextBlock j)).val := by
    intro j
    have hh := hm j
    dsimp only [z]
    omega
  have hc := extraOriginalCyclicMono z hz
  intro j
  have hv := congrArg Fin.val (hc j)
  have hf := (f j).isLt
  have h0 := (f 0).isLt
  apply Fin.ext
  dsimp only [z] at hv
  omega

private theorem zero_block_next (f a b e : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (outerProfile f a b e))) (j : Block)
    (ha : (a j).val=0) (hA : (a (nextBlock j)).val=0)
    (hAA : (a (nextBlock (nextBlock j))).val=0)
    (hg : (f (nextBlock j)).val=0) :
    (f (nextBlock (nextBlock j))).val=0 ∧ (e (nextBlock j)).val=0 := by
  have hs := (at_blocks f a b e p y h j).2.2
  have hs' :
      Step 2 (p (blockAt j 2)) (y (blockAt j 2)) (y (blockAt j 3)) ⟨1,0,1⟩ ∧
      Step 3 (p (blockAt j 3)) (y (blockAt j 3)) (y (blockAt (nextBlock j) 0)) ⟨1,0,0⟩ := by
    simpa only [tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,hg,hA,if_true] using hs
  have hb := zero_tail_bound _ _ _ _ _ hs'.1 hs'.2
  have hy := (block_constraints f a b e p y h (nextBlock j)).2.1 hA hAA
  have hf := (f (nextBlock (nextBlock j))).isLt
  have he := (e (nextBlock j)).isLt
  constructor <;> omega

private theorem constant_words (f a b e : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (outerProfile f a b e))) :
    (∀ j, a j=a 0) ∧ (∀ j, f j=f 0) := by
  have ha := extraOriginalCyclicMono a
    (fun j => (block_constraints f a b e p y h j).1)
  have hab : (a 0).val=0 ∨ (a 0).val=1 := by have := (a 0).isLt; omega
  refine ⟨ha,?_⟩
  apply antitone_constant f
  intro j
  rcases hab with hz|ho
  · have haz (i : Block) : (a i).val=0 := by rw [ha i]; exact hz
    have hzj : (f j).val=0 → (f (nextBlock j)).val=0 := by
      intro hf
      have hp := zero_block_next f a b e p y h (prevBlock j)
        (haz _) (haz _) (haz _) (by simpa only [next_prev] using hf)
      simpa only [next_prev] using hp.1
    have hf := (f j).isLt
    have hg := (f (nextBlock j)).isLt
    omega
  · have hao (i : Block) : (a i).val=1 := by rw [ha i]; exact ho
    exact (block_constraints f a b e p y h j).2.2.1 (hao _) (hao _)

private theorem fixed_profile_eq (a b e : Block → Bit) :
    outerProfile (fun _ => 1) a b e =
      Rec0Rotation.CompactRootPredecessor.predecessorProfile a e := by
  funext i
  have h1 : (1 : Bit).val=1 := rfl
  have hn : ¬(1 : Nat)=0 := by decide
  have hsub (v : Nat) : 4+5*v-1=3+5*v := by omega
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  rcases hc with hc|hc|hc|hc
  all_goals
    simp only [outerProfile,Rec0Rotation.CompactRootPredecessor.predecessorProfile,
      hc,tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,h1,hn,if_false,hsub] <;> rfl

/-- Another incoming original cyclic column removes the variable root word.
The two nonzero-root alternatives are the existing fixed-root classification.
The zero-root case is an intermediate profile, not a fixed-center assertion. -/
theorem variable_root_extra_link_words (f a b e : Block → Bit)
    (he : ∀ j, Admissible (f j) (a j) (e j))
    (p : Time80 → Port) (y : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (outerProfile f a b e))) :
    ((∀ j, f j=0) ∧ (∀ j, a j=0) ∧ ∀ j, e j=0) ∨
    ((∀ j, f j=1) ∧
      (((∀ j, a j=0) ∧ ∀ j, e j=1) ∨
       ((∀ j, a j=1) ∧ ∀ j, e j=0))) := by
  have hw := constant_words f a b e p y h
  have hfb : (f 0).val=0 ∨ (f 0).val=1 := by have := (f 0).isLt; omega
  rcases hfb with hfz0|hfo0
  · have hfz (j : Block) : (f j).val=0 := by rw [hw.2 j]; exact hfz0
    have hab : (a 0).val=0 ∨ (a 0).val=1 := by have := (a 0).isLt; omega
    rcases hab with haz0|hao0
    · have haz (j : Block) : (a j).val=0 := by rw [hw.1 j]; exact haz0
      refine Or.inl ⟨?_,?_,?_⟩
      · intro j
        apply Fin.ext
        exact hfz j
      · intro j
        apply Fin.ext
        exact haz j
      · intro j
        have hh := zero_block_next f a b e p y h (prevBlock j)
          (haz _) (haz _) (haz _) (hfz _)
        apply Fin.ext
        simpa only [next_prev] using hh.2
    · have hao (j : Block) : (a j).val=1 := by rw [hw.1 j]; exact hao0
      have hc := block_constraints f a b e p y h 0
      have hb := hc.2.2.2.1 (hao _) (hao _) (hfz _)
      have hs := (at_blocks f a b e p y h 0).2.2.2
      have hn : ¬(1 : Nat)=0 := by decide
      have hs' : Step 3 (p (blockAt 0 3)) (y (blockAt 0 3))
          (y (blockAt (nextBlock 0) 0)) ⟨0,1,0⟩ := by
        simpa only [Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,hfz (nextBlock 0),hao (nextBlock 0),
          hb,if_true,if_false,hn] using hs
      have hp := odd_positive _ _ _ hs'
      have hy := (block_constraints f a b e p y h (nextBlock 0)).2.2.2.2
        (hao _) (hao _) (hfz _)
      have hez := he (nextBlock 0) (hfz _) (hao _)
      omega
  · have hfo (j : Block) : f j=1 := by
      apply Fin.ext
      rw [hw.2 j]
      exact hfo0
    have hfeq : f=(fun _ => 1) := funext hfo
    have hprofile : outerProfile f a b e =
        Rec0Rotation.CompactRootPredecessor.predecessorProfile a e := by
      rw [hfeq]
      exact fixed_profile_eq a b e
    have hh :
        Link (Rec0Rotation.CompactRootPredecessor.liftEighty p)
          (Rec0Rotation.CompactRootPredecessor.liftEighty y)
          (Rec0Rotation.CompactRootPredecessor.liftEighty
            (Rec0Rotation.CompactRootPredecessor.predecessorProfile a e)) := by
      simpa only [hprofile] using h
    exact Or.inr ⟨hfo,
      Rec0Rotation.CompactRootPredecessor.outer_link_forces_constant_words a e p y hh⟩

def zeroExtraColumn (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 1
  | 1 => 5
  | 2 => 11
  | _ => 10

def zeroExtraProfile (l d : Block → Bit) (i : Time80) : Port :=
  let j := extraVariableBlock i
  match i.val%4 with
  | 0 => ⟨(l j).val,0,1+(l j).val⟩
  | 1 => ⟨1,0,0⟩
  | 2 => ⟨(d j).val,1,9-(d j).val⟩
  | _ => ⟨1,1,0⟩

private theorem zero_steps (l d : Bit) :
    Step 0 ⟨l.val,0,1+l.val⟩ 1 5 ⟨0,0,4⟩ ∧
    Step 1 ⟨1,0,0⟩ 5 11 ⟨0,0,0⟩ ∧
    Step 2 ⟨d.val,1,9-d.val⟩ 11 10 ⟨1,0,1⟩ ∧
    Step 3 ⟨1,1,0⟩ 10 1 ⟨1,0,0⟩ := by
  have hl := l.isLt
  have hd := d.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] <;> omega

private theorem zero_outer_link (l d : Block → Bit) :
    Link (liftEighty (zeroExtraProfile l d)) (liftEighty zeroExtraColumn)
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have hs := zero_steps (l (extraVariableBlock j)) (d (extraVariableBlock j))
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have ht : (((i.val+1)%240)%80)%4=(i.val%4+1)%4 := by omega
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (extraOriginalPhaseStep _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc
  · simpa only [j,liftEighty,zeroExtraProfile,zeroExtraColumn,outerProfile,
      tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,tick,h4,ht,hc,Fin.val_zero,if_true] using hs.1
  · simpa only [j,liftEighty,zeroExtraProfile,zeroExtraColumn,outerProfile,
      tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,tick,h4,ht,hc,Fin.val_zero,if_true] using hs.2.1
  · simpa only [j,liftEighty,zeroExtraProfile,zeroExtraColumn,outerProfile,
      tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,tick,h4,ht,hc,Fin.val_zero,if_true] using hs.2.2.1
  · simpa only [j,liftEighty,zeroExtraProfile,zeroExtraColumn,outerProfile,
      tailCoefficient,Rec0Rotation.CompactVariableRoot.tailLow,tailHigh,tick,h4,ht,hc,Fin.val_zero,if_true] using hs.2.2.2

/-- The surviving zero-root case has an exact additional column for arbitrary
two binary words. Both original Links and the existing inverse are retained;
there is no claim that the resulting outer profile matches a donor. -/
theorem zero_root_two_links (l d : Block → Bit) :
    Link (liftEighty (zeroExtraProfile l d)) (liftEighty zeroExtraColumn)
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))) ∧
    Link (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0)))
      (liftEighty (outerColumn (fun _ => 0) (fun _ => 0) (fun _ => 0)))
      (liftEighty (rootFamily (fun _ => 0))) ∧
    rebuild (liftEighty (zeroExtraProfile l d))
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))) = liftEighty zeroExtraColumn := by
  have ho := zero_outer_link l d
  have hi := (variable_root_predecessor_construct
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (by intro j _ _; rfl)).1
  exact ⟨ho,hi,rebuild_eq _ _ _ ho⟩

#print axioms variable_root_extra_link_words
#print axioms zero_root_two_links
end Rec0Rotation.CompactVariableRootExtraLink
