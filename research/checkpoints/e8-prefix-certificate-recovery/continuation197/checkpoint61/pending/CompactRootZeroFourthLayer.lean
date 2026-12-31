import CompactRootZeroThirdLayer
import Lean.PrivateName

/-! Mixed-h continuation of the A branch. An actual incoming cyclic Link
forces h constant; the h=0 branch has an exact two-word parametrization.
The h=1 common interface and later outer links are separate results. -/
namespace Rec0Rotation.CompactRootZeroFourthLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootZeroThirdLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

macro "zeroFourthOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.phase_step))

macro "zeroFourthOriginalLift" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.lifted_step))

macro "zeroFourthOriginalExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroLayer
    `Rec0Rotation.CompactRootZeroLayer.four_ext))

macro "zeroFourthOriginalCyclicMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.cyclic_mono_constant))

macro "zeroFourthOriginalIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.index))

macro "zeroFourthOriginalBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.block))

macro "zeroFourthOriginalNextBlock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.nextBlock))

macro "zeroFourthOriginalNext80" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.next80))

macro "zeroFourthOriginalPhaseIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.phase_index))

macro "zeroFourthOriginalBlockIndex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.block_index))

macro "zeroFourthOriginalNextZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.next_index_zero))

macro "zeroFourthOriginalNextOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.next_index_one))

macro "zeroFourthOriginalNextTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.next_index_two))

macro "zeroFourthOriginalNextThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootZeroThirdLayer
    `Rec0Rotation.CompactRootZeroThirdLayer.next_index_three))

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

private theorem third_profile_index (h v : Block → Bit)
    (j : Block) (r : Fin 4) :
    zeroThirdProfile h v (index j r) =
      match r.val with
      | 0 => ⟨1,0,0⟩
      | 1 => ⟨0,1,0⟩
      | 2 => ⟨(v j).val,0,4+5*(h j).val-(v j).val⟩
      | _ => ⟨0,(h j).val,0⟩ := by
  unfold zeroThirdProfile
  change (match (index j r).val%4 with
    | 0 => (⟨1,0,0⟩ : Port)
    | 1 => ⟨0,1,0⟩
    | 2 => ⟨(v (block (index j r))).val,0,
        4+5*(h (block (index j r))).val-(v (block (index j r))).val⟩
    | _ => ⟨0,(h (block (index j r))).val,0⟩) = _
  rw [phase_index,block_index]

private theorem third_blocks (h v : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (hl : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroThirdProfile h v))) (j : Block) :
    Step 0 (p (index j 0)) (x (index j 0)) (x (index j 1)) ⟨1,0,0⟩ ∧
    Step 1 (p (index j 1)) (x (index j 1)) (x (index j 2)) ⟨0,1,0⟩ ∧
    Step 2 (p (index j 2)) (x (index j 2)) (x (index j 3))
      ⟨(v j).val,0,4+5*(h j).val-(v j).val⟩ ∧
    Step 3 (p (index j 3)) (x (index j 3))
      (x (index (nextBlock j) 0)) ⟨0,(h j).val,0⟩ := by
  have hs (i : Time80) :
      Step i.val (p i) (x i) (x (next80 i)) (zeroThirdProfile h v i) :=
    zeroFourthOriginalLift p (zeroThirdProfile h v) x hl i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,third_profile_index,next_zero] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,third_profile_index,next_one] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,third_profile_index,next_two] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,third_profile_index,next_three] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 3))

private theorem zero_start (v : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨1,0,0⟩)
    (h1 : Step 1 p1 x1 x2 ⟨0,1,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨v.val,0,4-v.val⟩) :
    x0=11+5*v.val ∧ x1=1+5*v.val ∧ x2=4+9*v.val := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  rcases hv with hv|hv
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hv] at h0 h1 h2 <;>
      (refine ⟨?_,?_,?_⟩ <;> omega)

private theorem next_zero_forces_zero (h v V : Bit)
    (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (hn : x4=11+5*V.val)
    (hs : Step 0 p0 x0 x1 ⟨1,0,0⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨v.val,0,4+5*h.val-v.val⟩ ∧
      Step 3 p3 x3 x4 ⟨0,h.val,0⟩) : h.val=0 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have hh : h.val=0 ∨ h.val=1 := by have := h.isLt; omega
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  have hV : V.val=0 ∨ V.val=1 := by have := V.isLt; omega
  rcases hh with hh|hh
  · exact hh
  · rcases hv with hv|hv <;> rcases hV with hV|hV
    all_goals
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hh,hv,hV] at hs <;> omega

/-- One original incoming cyclic Link makes the A profile's h word constant.
The h=1 interface is already the existing B fourthProfile. -/
theorem zero_fourth_forces_constant_h (h v : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (hl : Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroThirdProfile h v))) :
    ∀ j, h j=h 0 := by
  have hs := third_blocks h v p x hl
  have hm (j : Block) : (h j).val≤(h (nextBlock j)).val := by
    by_cases hn : (h (nextBlock j)).val=0
    · have hnext := hs (nextBlock j)
      have h2 : Step 2 (p (index (nextBlock j) 2))
          (x (index (nextBlock j) 2)) (x (index (nextBlock j) 3))
          ⟨(v (nextBlock j)).val,0,4-(v (nextBlock j)).val⟩ := by
        simpa only [hn,Nat.mul_zero,Nat.add_zero] using hnext.2.2.1
      have hx := (zero_start (v (nextBlock j)) _ _ _ _ _ _ _
        hnext.1 hnext.2.1 h2).1
      have hz := next_zero_forces_zero (h j) (v j) (v (nextBlock j))
        _ _ _ _ _ _ _ _ _ hx (hs j)
      omega
    · have hh := (h j).isLt
      have hH := (h (nextBlock j)).isLt
      omega
  exact zeroFourthOriginalCyclicMono h hm

def zeroFourthColumn (v : Block → Bit) (i : Time80) : Nat :=
  let j := block i
  match i.val%4 with
  | 0 => 11+5*(v j).val
  | 1 => 1+5*(v j).val
  | 2 => 4+9*(v j).val
  | _ => 5+3*(v (nextBlock j)).val

def zeroFourthProfile (v l a : Block → Bit) (i : Time80) : Port :=
  let j := block i
  let V := (v (nextBlock j)).val
  match i.val%4 with
  | 0 => ⟨(l j).val,1,1+5*(v j).val+(l j).val⟩
  | 1 => ⟨1-(v j).val,0,0⟩
  | 2 => ⟨(a j).val,(v j).val,1+3*V+(v j).val-(a j).val⟩
  | _ => ⟨1-V,0,0⟩

private theorem zero_four_steps (v V l a : Bit) :
    Step 0 ⟨l.val,1,1+5*v.val+l.val⟩
      (11+5*v.val) (1+5*v.val) ⟨1,0,0⟩ ∧
    Step 1 ⟨1-v.val,0,0⟩ (1+5*v.val) (4+9*v.val) ⟨0,1,0⟩ ∧
    Step 2 ⟨a.val,v.val,1+3*V.val+v.val-a.val⟩
      (4+9*v.val) (5+3*V.val) ⟨v.val,0,4-v.val⟩ ∧
    Step 3 ⟨1-V.val,0,0⟩ (5+3*V.val) (11+5*V.val) ⟨0,0,0⟩ := by
  have hv : v.val=0 ∨ v.val=1 := by have := v.isLt; omega
  have hV : V.val=0 ∨ V.val=1 := by have := V.isLt; omega
  have hl := l.isLt
  have ha := a.isLt
  rcases hv with hv|hv <;> rcases hV with hV|hV
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hv,hV] <;> omega

private theorem zero_four_iff (v V : Bit) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 x4 : Nat) (hn : x4=11+5*V.val) :
    (Step 0 p0 x0 x1 ⟨1,0,0⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨v.val,0,4-v.val⟩ ∧
      Step 3 p3 x3 x4 ⟨0,0,0⟩) ↔
    ∃ l a : Bit,
      x0=11+5*v.val ∧ x1=1+5*v.val ∧ x2=4+9*v.val ∧ x3=5+3*V.val ∧
      p0=⟨l.val,1,1+5*v.val+l.val⟩ ∧ p1=⟨1-v.val,0,0⟩ ∧
      p2=⟨a.val,v.val,1+3*V.val+v.val-a.val⟩ ∧ p3=⟨1-V.val,0,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    have hv := v.isLt
    have hV := V.isLt
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    let l : Bit := ⟨l0,by omega⟩
    let a : Bit := ⟨l2,by omega⟩
    have hvc : v.val=0 ∨ v.val=1 := by omega
    have hVc : V.val=0 ∨ V.val=1 := by omega
    rcases hvc with hvc|hvc <;> rcases hVc with hVc|hVc
    all_goals
      refine ⟨l,a,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (try dsimp only [l,a]) <;>
          first | omega | (congr 1 <;> (try dsimp only [l,a]) <;> omega)
  · rintro ⟨l,a,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [hn]
    exact zero_four_steps v V l a

private theorem fourth_column_index (v : Block → Bit) (j : Block) (r : Fin 4) :
    zeroFourthColumn v (index j r) =
      match r.val with
      | 0 => 11+5*(v j).val
      | 1 => 1+5*(v j).val
      | 2 => 4+9*(v j).val
      | _ => 5+3*(v (nextBlock j)).val := by
  simp only [zeroFourthColumn,phase_index,block_index]

private theorem fourth_profile_index (v l a : Block → Bit)
    (j : Block) (r : Fin 4) :
    zeroFourthProfile v l a (index j r) =
      match r.val with
      | 0 => ⟨(l j).val,1,1+5*(v j).val+(l j).val⟩
      | 1 => ⟨1-(v j).val,0,0⟩
      | 2 => ⟨(a j).val,(v j).val,
          1+3*(v (nextBlock j)).val+(v j).val-(a j).val⟩
      | _ => ⟨1-(v (nextBlock j)).val,0,0⟩ := by
  simp only [zeroFourthProfile,phase_index,block_index]

private theorem zero_fourth_link (v l a : Block → Bit) :
    Link (liftEighty (zeroFourthProfile v l a))
      (liftEighty (zeroFourthColumn v))
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) := by
  have all80 (i : Time80) :
      Step i.val (zeroFourthProfile v l a i) (zeroFourthColumn v i)
        (zeroFourthColumn v (next80 i)) (zeroThirdProfile (fun _ => 0) v i) := by
    let j := block i
    have hs := zero_four_steps (v j) (v (nextBlock j)) (l j) (a j)
    have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
    rcases hc with hc|hc|hc|hc
    · have hi : i=index j 0 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+0
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa only [phase_index,next_zero,
        fourth_column_index,fourth_profile_index,third_profile_index,
        Fin.val_zero,Nat.mul_zero,Nat.add_zero] using hs.1
    · have hi : i=index j 1 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+1
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa only [phase_index,next_one,
        fourth_column_index,fourth_profile_index,third_profile_index,
        Fin.val_zero,Nat.mul_zero,Nat.add_zero] using hs.2.1
    · have hi : i=index j 2 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+2
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa only [phase_index,next_two,
        fourth_column_index,fourth_profile_index,third_profile_index,
        Fin.val_zero,Nat.mul_zero,Nat.add_zero] using hs.2.2.1
    · have hi : i=index j 3 := by
        apply Fin.ext
        change i.val=4*(i.val/4)+3
        omega
      rw [hi]
      apply (zeroFourthOriginalPhase _ _ _ _ _).mpr
      simpa only [phase_index,next_three,
        fourth_column_index,fourth_profile_index,third_profile_index,
        Fin.val_zero,Nat.mul_zero,Nat.add_zero] using hs.2.2.2
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have hh := all80 j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,zeroFourthOriginalNext80,
    Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht] using hh

/-- Complete original-Link parametrization of the h=0 continuation.
Both free words are recovered from the same incoming profile. -/
theorem zero_fourth_zero_incoming_iff (v : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x)
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) ↔
    ∃ l a : Block → Bit, p=zeroFourthProfile v l a ∧ x=zeroFourthColumn v := by
  constructor
  · intro h
    have hs := third_blocks (fun _ => 0) v p x h
    have hz (j : Block) : x (index j 0)=11+5*(v j).val := by
      have hh := hs j
      exact (zero_start (v j) _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2.1).1
    have hj (j : Block) := (zero_four_iff (v j) (v (nextBlock j))
      _ _ _ _ _ _ _ _ _ (hz (nextBlock j))).mp (hs j)
    let l : Block → Bit := fun j => Classical.choose (hj j)
    let a : Block → Bit := fun j => Classical.choose (Classical.choose_spec (hj j))
    have hf (j : Block) := Classical.choose_spec (Classical.choose_spec (hj j))
    refine ⟨l,a,?_,?_⟩
    · apply zeroFourthOriginalExt
      · intro j
        change p (index j 0)=zeroFourthProfile v l a (index j 0)
        simpa only [fourth_profile_index] using (hf j).2.2.2.2.1
      · intro j
        change p (index j 1)=zeroFourthProfile v l a (index j 1)
        simpa only [fourth_profile_index] using (hf j).2.2.2.2.2.1
      · intro j
        change p (index j 2)=zeroFourthProfile v l a (index j 2)
        simpa only [fourth_profile_index] using (hf j).2.2.2.2.2.2.1
      · intro j
        change p (index j 3)=zeroFourthProfile v l a (index j 3)
        simpa only [fourth_profile_index] using (hf j).2.2.2.2.2.2.2
    · apply zeroFourthOriginalExt
      · intro j
        change x (index j 0)=zeroFourthColumn v (index j 0)
        simpa only [fourth_column_index] using (hf j).1
      · intro j
        change x (index j 1)=zeroFourthColumn v (index j 1)
        simpa only [fourth_column_index] using (hf j).2.1
      · intro j
        change x (index j 2)=zeroFourthColumn v (index j 2)
        simpa only [fourth_column_index] using (hf j).2.2.1
      · intro j
        change x (index j 3)=zeroFourthColumn v (index j 3)
        simpa only [fourth_column_index] using (hf j).2.2.2.1
  · rintro ⟨l,a,rfl,rfl⟩
    exact zero_fourth_link v l a

/-- Every v,l,a gives this original Link and its existing inverse.
No donor profile is inferred. -/
theorem zero_fourth_zero_extension (v l a : Block → Bit) :
    Link (liftEighty (zeroFourthProfile v l a))
      (liftEighty (zeroFourthColumn v))
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) ∧
    rebuild (liftEighty (zeroFourthProfile v l a))
      (liftEighty (zeroThirdProfile (fun _ => 0) v)) =
        liftEighty (zeroFourthColumn v) := by
  have h := zero_fourth_link v l a
  exact ⟨h,rebuild_eq _ _ _ h⟩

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
      (x (index (nextBlock j) 0)) ⟨1-(v (nextBlock j)).val,0,0⟩ := by
  have hs (i : Time80) :
      Step i.val (p i) (x i) (x (next80 i)) (zeroFourthProfile v l a i) :=
    zeroFourthOriginalLift p (zeroFourthProfile v l a) x hl i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,fourth_profile_index,next_zero] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,fourth_profile_index,next_one] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,fourth_profile_index,next_two] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,fourth_profile_index,next_three] using
      (zeroFourthOriginalPhase _ _ _ _ _).mp (hs (index j 3))

#print axioms zero_fourth_forces_constant_h
#print axioms zero_fourth_zero_incoming_iff
#print axioms zero_fourth_zero_extension
end Rec0Rotation.CompactRootZeroFourthLayer
