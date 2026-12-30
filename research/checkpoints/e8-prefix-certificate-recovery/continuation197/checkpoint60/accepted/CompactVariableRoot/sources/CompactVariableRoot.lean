import CompactFixedRootCenter
import W20Spatial.Inverse

/-! Immediate predecessors of a variable moving-edge root profile.
This is an intermediate physical profile, not a claim that the accepted
fixed center accepts every value of f. All Links retain the cyclic seam. -/
namespace Rec0Rotation.CompactVariableRoot
open W20Spatial W20ScalarT240
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

abbrev Block := Fin 20
abbrev Bit := Fin 2
abbrev Time80 := Fin 80

def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩
def liftEighty {α : Type} (f : Time80 → α) : Time → α :=
  fun i => f ⟨i.val%80,by omega⟩

def rootFamily (f : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨(f (block i)).val,0,(f (block i)).val⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨1,0,9⟩
  | _ => ⟨0,1,0⟩

def tailCoefficient (f a b : Bit) : Nat :=
  if f.val=0 then (if a.val=0 then 1 else 4+5*b.val) else 6+2*a.val

def tailLow (f a : Bit) : Nat :=
  if f.val=0 then (if a.val=0 then 1 else 0) else a.val

def tailHigh (f a b : Bit) : Nat :=
  if f.val=0 then (if a.val=0 then 0 else b.val) else 0

def Admissible (f a e : Bit) : Prop :=
  f.val=0 → a.val=1 → e.val=0

def outerColumn (f a b : Block → Bit) (i : Time80) : Nat :=
  let j := block i
  match i.val%4 with
  | 0 => 4+5*(a j).val+9*(f j).val
  | 1 => 4+5*(a j).val
  | 2 => 9
  | _ => tailCoefficient (f (nextBlock j)) (a (nextBlock j)) (b j)

def outerProfile (f a b e : Block → Bit) (i : Time80) : Port :=
  let j := block i
  let g := f (nextBlock j)
  let A := a (nextBlock j)
  match i.val%4 with
  | 0 => ⟨(e j).val,(f j).val,4+5*(a j).val-(f j).val+(e j).val⟩
  | 1 => ⟨0,(a j).val,0⟩
  | 2 => ⟨1,0,tailCoefficient g A (b j)⟩
  | _ => ⟨tailLow g A,tailHigh g A (b j),0⟩

private theorem scalar_steps (f g a A b e : Bit) (he : Admissible f a e) :
    Step 0 ⟨e.val,f.val,4+5*a.val-f.val+e.val⟩
      (4+5*a.val+9*f.val) (4+5*a.val) ⟨f.val,0,f.val⟩ ∧
    Step 1 ⟨0,a.val,0⟩ (4+5*a.val) 9 ⟨0,1,0⟩ ∧
    Step 2 ⟨1,0,tailCoefficient g A b⟩ 9 (tailCoefficient g A b) ⟨1,0,9⟩ ∧
    Step 3 ⟨tailLow g A,tailHigh g A b,0⟩
      (tailCoefficient g A b) (4+5*A.val+9*g.val) ⟨0,1,0⟩ := by
  have hf := f.isLt
  have hg := g.isLt
  have ha := a.isLt
  have hA := A.isLt
  have hb := b.isLt
  have he' := e.isLt
  unfold Admissible at he
  by_cases hgz : g.val=0 <;> by_cases hAz : A.val=0
  all_goals
    simp [tailCoefficient,tailLow,tailHigh,hgz,hAz,if_true,if_false,
      Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] <;> omega

/-- Complete four-step classification with the next block's actual phase-zero
coefficient specified. Both carries and the extra 4/9 choice are retained. -/
theorem variable_root_four_steps_iff
    (f g A : Bit) (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (hn : x4=4+5*A.val+9*g.val) :
    (Step 0 p0 x0 x1 ⟨f.val,0,f.val⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,0,9⟩ ∧
      Step 3 p3 x3 x4 ⟨0,1,0⟩) ↔
    ∃ a b e : Bit, Admissible f a e ∧
      x0=4+5*a.val+9*f.val ∧ x1=4+5*a.val ∧ x2=9 ∧
      x3=tailCoefficient g A b ∧
      p0=⟨e.val,f.val,4+5*a.val-f.val+e.val⟩ ∧
      p1=⟨0,a.val,0⟩ ∧ p2=⟨1,0,tailCoefficient g A b⟩ ∧
      p3=⟨tailLow g A,tailHigh g A b,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    have hf := f.isLt
    have hg := g.isLt
    have hA := A.isLt
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    have hx1 : x1=4 ∨ x1=9 := by omega
    have hx3 : x3≤9 := by omega
    let a : Bit := ⟨(x1-4)/5,by omega⟩
    let b : Bit := ⟨(x3-4)/5,by omega⟩
    let e : Bit := ⟨l0,by omega⟩
    refine ⟨a,b,e,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      by_cases hgz : g.val=0 <;> by_cases hAz : A.val=0
      all_goals
        try simp only [Admissible,tailCoefficient,tailLow,tailHigh,hgz,hAz,
          if_true,if_false]
        try dsimp only [a,b,e]
        first | omega | (congr 1 <;> (try dsimp) <;> omega)
  · rintro ⟨a,b,e,he,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [hn]
    exact scalar_steps f g a A b e he

private theorem phase_step (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2=t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]

private theorem block_next_same (i : Time80) (h : i.val%4<3) :
    block (next80 i)=block i := by
  apply Fin.ext
  dsimp [block,next80]
  have := i.isLt
  omega

private theorem block_next_wrap (i : Time80) (h : i.val%4=3) :
    block (next80 i)=nextBlock (block i) := by
  apply Fin.ext
  dsimp [block,next80,nextBlock]
  have := i.isLt
  omega

private theorem all_steps (f a b e : Block → Bit)
    (he : ∀ j, Admissible (f j) (a j) (e j)) :
    ∀ i, Step i.val (outerProfile f a b e i) (outerColumn f a b i)
      (outerColumn f a b (next80 i)) (rootFamily f i) := by
  intro i
  let j := block i
  have hs := scalar_steps (f j) (f (nextBlock j))
    (a j) (a (nextBlock j)) (b j) (e j) (he j)
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (phase_step _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc
  · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
    have hj := block_next_same i (by omega)
    simpa only [outerProfile,outerColumn,rootFamily,hc,hn,hj,j] using hs.1
  · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
    simpa only [outerProfile,outerColumn,rootFamily,hc,hn,j] using hs.2.1
  · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
    have hj := block_next_same i (by omega)
    simpa only [outerProfile,outerColumn,rootFamily,hc,hn,hj,j] using hs.2.2.1
  · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
    have hj := block_next_wrap i hc
    simpa only [outerProfile,outerColumn,rootFamily,hc,hn,hj,j] using hs.2.2.2

/-- Every admissible twenty-block choice gives one original physical Link
and its exact existing inverse reconstruction, including 79-to-0/239-to-0. -/
theorem variable_root_predecessor_construct (f a b e : Block → Bit)
    (he : ∀ j, Admissible (f j) (a j) (e j)) :
    Link (liftEighty (outerProfile f a b e)) (liftEighty (outerColumn f a b))
      (liftEighty (rootFamily f)) ∧
    rebuild (liftEighty (outerProfile f a b e)) (liftEighty (rootFamily f)) =
      liftEighty (outerColumn f a b) := by
  have h : Link (liftEighty (outerProfile f a b e)) (liftEighty (outerColumn f a b))
      (liftEighty (rootFamily f)) := by
    intro i
    let j : Time80 := ⟨i.val%80,by omega⟩
    have hh := all_steps f a b e he j
    have h4 : (i.val%80)%4=i.val%4 := by omega
    have h2 : (i.val%80)%2=i.val%2 := by omega
    have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
    simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,
      clock,advance,h4,h2,ht] using hh
  exact ⟨h,rebuild_eq _ _ _ h⟩

#print axioms variable_root_four_steps_iff
#print axioms variable_root_predecessor_construct
end Rec0Rotation.CompactVariableRoot
