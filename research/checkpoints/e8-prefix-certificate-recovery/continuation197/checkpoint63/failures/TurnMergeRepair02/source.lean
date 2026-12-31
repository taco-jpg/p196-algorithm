import CompactRootOneFourthLayer
import Lean.PrivateName

/-! A finite outward merge of actual original Links. No donor membership,
unbounded extension, or whole-row return is assumed or concluded. -/
namespace Rec0Rotation.CompactRootTurnMerge
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootOneFourthLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "turnMergeMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.cyclic_mono_constant))
macro "turnMergeExt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.four_ext))
macro "turnMergeLiftedStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.lifted_column_step))

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def prevBlock (j : Block) : Block := ⟨(j.val+19)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

private def ports (p0 p1 p2 p3 : Port) (i : Time80) : Port :=
  match i.val%4 with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3
def phaseColumn (x0 x1 x2 x3 : Nat) (i : Time80) : Nat :=
  match i.val%4 with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3

def mergeProfile : Time80 → Port :=
  ports ⟨1,0,1⟩ ⟨1,0,0⟩ ⟨0,1,1⟩ ⟨0,1,0⟩
private def lowProfile : Time80 → Port :=
  ports ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨0,1,3⟩ ⟨1,1,0⟩
private def highProfile : Time80 → Port :=
  ports ⟨1,1,5⟩ ⟨1,1,0⟩ ⟨0,1,8⟩ ⟨0,1,0⟩
private def impossibleProfile : Time80 → Port :=
  ports ⟨1,1,0⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩

private def lowSecond (z : Block → Bit) (i : Time80) : Port :=
  ports ⟨(z (block i)).val,0,5+(z (block i)).val⟩
    ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩ i
private def highSecond (z v : Block → Bit) (i : Time80) : Port :=
  ports ⟨(z (block i)).val,1,7+(z (block i)).val⟩
    ⟨0,1,0⟩ ⟨(v (block i)).val,0,1-(v (block i)).val⟩ ⟨0,0,0⟩ i

private def Four (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (q0 q1 q2 q3 : Port) : Prop :=
  Step 0 p0 x0 x1 q0 ∧ Step 1 p1 x1 x2 q1 ∧
  Step 2 p2 x2 x3 q2 ∧ Step 3 p3 x3 x4 q3

private theorem bit_cases (b : Bit) : b=0 ∨ b=1 := by
  have h : b.val=0 ∨ b.val=1 := by have := b.isLt; omega
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega
private theorem block_index (j : Block) (r : Fin 4) :
    block (index j r)=j := by apply Fin.ext; dsimp [block,index]; omega
private theorem next_prev (j : Block) : nextBlock (prevBlock j)=j := by
  apply Fin.ext
  dsimp [nextBlock,prevBlock]
  have := j.isLt
  omega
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

private theorem phase_step (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2=t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]

private theorem blocks (p q : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty q)) (j : Block) :
    Four (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
      (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))
      (x (index (nextBlock j) 0))
      (q (index j 0)) (q (index j 1)) (q (index j 2)) (q (index j 3)) := by
  have hs (i : Time80) : Step i.val (p i) (x i) (x (next80 i)) (q i) :=
    turnMergeLiftedStep p q x h i
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,next_index_zero] using
      (phase_step _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,next_index_one] using
      (phase_step _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,next_index_two] using
      (phase_step _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,next_index_three] using
      (phase_step _ _ _ _ _).mp (hs (index j 3))

private theorem decreasing_constant (a : Block → Bit)
    (h : ∀ j, (a (nextBlock j)).val≤(a j).val) : ∀ j, a j=a 0 := by
  let b : Block → Bit := fun j => ⟨1-(a j).val,by omega⟩
  have hm (j : Block) : (b j).val≤(b (nextBlock j)).val := by
    have hh := h j
    dsimp [b]
    omega
  have hb : ∀ j, b j=b 0 := turnMergeMono b hm
  intro j
  have hh := congrArg Fin.val (hb j)
  have hj := (a j).isLt
  have h0 := (a 0).isLt
  dsimp [b] at hh
  apply Fin.ext
  omega

private theorem turn_start (f g : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat) (hg : p1.hi=g.val)
    (hs : Step 0 p0 x0 x1 ⟨f.val,1,8+f.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧ Step 2 p2 x2 x3 ⟨0,1,0⟩) :
    x0=5*g.val+9*f.val ∧ x1=9+5*g.val ∧ x2=9 := by
  rcases hs with ⟨s0,s1,s2⟩
  have hx2 : x2=9 := by
    rcases p2 with ⟨lo,hi,delay⟩
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at s2
    omega
  have hx1 : x1=9+5*g.val := by
    rcases p1 with ⟨lo,hi,delay⟩
    change hi=g.val at hg
    have qa := Nat.mod_add_div (x1+lo) 10
    have qb := Nat.mod_add_div x1 10
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at s1
    omega
  have hx0 : x0=5*g.val+9*f.val := by
    rcases p0 with ⟨lo,hi,delay⟩
    rcases bit_cases f with rfl|rfl <;> rcases bit_cases g with rfl|rfl
    all_goals
      simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at s0
      omega
  exact ⟨hx0,hx1,hx2⟩

private theorem turn_pair_constraints (f F g G e : Bit)
    (p0 p1 p2 p3 q0 q1 q2 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (he : p0.lo=e.val) (hg : p1.hi=g.val)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 (5*G.val+9*F.val)
      ⟨f.val,1,8+f.val⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩)
    (hq : Step 0 q0 y0 y1 p0 ∧ Step 1 q1 y1 y2 p1 ∧ Step 2 q2 y2 y3 p2) :
    (g.val=0 → G.val=0) ∧
    (g.val=0 → f.val=1 → F.val=1) ∧
    (g.val=0 → f.val=F.val → e.val=1) ∧
    (g.val=1 → G.val=1 →
      y0=5+3*F.val+9*e.val ∧ y1=10+3*F.val ∧ y2=2+5*F.val) := by
  have hstart := turn_start f g p0 p1 p2 x0 x1 x2 x3 hg
    ⟨hp.1,hp.2.1,hp.2.2.1⟩
  rcases hstart with ⟨rfl,rfl,rfl⟩
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  rcases q0 with ⟨a0,b0,c0⟩
  rcases q1 with ⟨a1,b1,c1⟩
  rcases q2 with ⟨a2,b2,c2⟩
  change l0=e.val at he
  change h1=g.val at hg
  subst l0
  subst h1
  rcases bit_cases f with rfl|rfl <;> rcases bit_cases F with rfl|rfl <;>
    rcases bit_cases g with rfl|rfl <;> rcases bit_cases G with rfl|rfl <;>
    rcases bit_cases e with rfl|rfl
  all_goals
    simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hp hq
    refine ⟨?_,?_,?_,?_⟩
    · omega
    · omega
    · omega
    · intro hg' hG'
      refine ⟨?_,?_,?_⟩ <;> omega

private theorem turn_one_tail (F : Bit) (p2 p3 : Port) (x3 : Nat)
    (h2 : Step 2 p2 9 x3 ⟨0,1,0⟩)
    (h3 : Step 3 p3 x3 (5+9*F.val) ⟨1,0,0⟩) :
    x3=12+5*F.val ∧ p2=⟨0,1,3+5*F.val⟩ ∧ p3=⟨1-F.val,1,0⟩ := by
  rcases p2 with ⟨l2,h2',d2⟩
  rcases p3 with ⟨l3,h3',d3⟩
  rcases bit_cases F with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h2 h3
    refine ⟨?_,?_,?_⟩
    all_goals first | omega | (congr 1 <;> omega)

private theorem turn_one_seam (F H E : Bit) (p2 p3 : Port) (y3 : Nat)
    (h2 : Step 2 p2 (2+5*F.val) y3 ⟨0,1,3+5*F.val⟩)
    (h3 : Step 3 p3 y3 (5+3*H.val+9*E.val) ⟨1-F.val,1,0⟩) :
    H=F ∧ E=F := by
  rcases p2 with ⟨l2,h2',d2⟩
  rcases p3 with ⟨l3,h3',d3⟩
  rcases bit_cases F with rfl|rfl <;> rcases bit_cases H with rfl|rfl <;>
    rcases bit_cases E with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h2 h3
    constructor <;> first | rfl | omega

private def caseProfile (f g : Bit) : Time80 → Port :=
  if g.val=0 then
    if f.val=0 then mergeProfile else impossibleProfile
  else if f.val=0 then lowProfile else highProfile

private theorem constant_block (f g : Bit) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 : Nat)
    (he : p0.lo=if g.val=0 then 1 else f.val) (hg : p1.hi=g.val)
    (hs : Four p0 p1 p2 p3 x0 x1 x2 x3 (5*g.val+9*f.val)
      ⟨f.val,1,8+f.val⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩) :
    p0=caseProfile f g 0 ∧ p1=caseProfile f g 1 ∧
    p2=caseProfile f g 2 ∧ p3=caseProfile f g 3 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  change l0=(if g.val=0 then 1 else f.val) at he
  change h1=g.val at hg
  rcases bit_cases f with rfl|rfl <;> rcases bit_cases g with rfl|rfl
  all_goals
    simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    simp at he hg
  · change (⟨l0,h0,d0⟩ : Port)=⟨1,0,1⟩ ∧ (⟨l1,h1,d1⟩ : Port)=⟨1,0,0⟩ ∧ (⟨l2,h2,d2⟩ : Port)=⟨0,1,1⟩ ∧ (⟨l3,h3,d3⟩ : Port)=⟨0,1,0⟩
    refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega
  · change (⟨l0,h0,d0⟩ : Port)=⟨0,0,5⟩ ∧ (⟨l1,h1,d1⟩ : Port)=⟨1,1,0⟩ ∧ (⟨l2,h2,d2⟩ : Port)=⟨0,1,3⟩ ∧ (⟨l3,h3,d3⟩ : Port)=⟨1,1,0⟩
    refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega
  · change (⟨l0,h0,d0⟩ : Port)=⟨1,1,0⟩ ∧ (⟨l1,h1,d1⟩ : Port)=⟨1,0,0⟩ ∧ (⟨l2,h2,d2⟩ : Port)=⟨0,1,0⟩ ∧ (⟨l3,h3,d3⟩ : Port)=⟨1,0,0⟩
    refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega
  · change (⟨l0,h0,d0⟩ : Port)=⟨1,1,5⟩ ∧ (⟨l1,h1,d1⟩ : Port)=⟨1,1,0⟩ ∧ (⟨l2,h2,d2⟩ : Port)=⟨0,1,8⟩ ∧ (⟨l3,h3,d3⟩ : Port)=⟨0,1,0⟩
    refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega

private theorem turn_index (f : Block → Bit) (j : Block) (r : Fin 4) :
    turnProfile f (index j r) =
      match r.val with
      | 0 => ⟨(f j).val,1,8+(f j).val⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨0,1,0⟩
      | _ => ⟨1,0,0⟩ := by
  have hb : (⟨(4*j.val+r.val)/4,by omega⟩ : Block)=j := by
    apply Fin.ext
    change (4*j.val+r.val)/4=j.val
    omega
  unfold turnProfile
  rw [phase_index]
  change (match r.val with
    | 0 => (⟨(f ⟨(4*j.val+r.val)/4,by omega⟩).val,1,
        8+(f ⟨(4*j.val+r.val)/4,by omega⟩).val⟩ : Port)
    | 1 => ⟨1,0,0⟩ | 2 => ⟨0,1,0⟩ | _ => ⟨1,0,0⟩) = _
  rw [hb]

private theorem impossible_start (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨1,1,0⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧ Step 2 p2 x2 x3 ⟨0,1,0⟩) :
    x0=18 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  omega

private theorem impossible_exit (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat)
    (hs : Four p0 p1 p2 p3 x0 x1 x2 x3 18
      ⟨1,1,0⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩) : False := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  omega

private theorem no_impossible_incoming (p : Time80 → Port) (x : Time80 → Nat) :
    ¬Link (liftEighty p) (liftEighty x) (liftEighty impossibleProfile) := by
  intro h
  have hs (j : Block) :
      Four (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
        (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))
        (x (index (nextBlock j) 0)) ⟨1,1,0⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩ := by
    simpa only [impossibleProfile,ports,phase_index] using blocks p _ x h j
  have hx (j : Block) : x (index j 0)=18 :=
    impossible_start _ _ _ _ _ _ _ ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
  exact impossible_exit _ _ _ _ _ _ _ _ (by
    simpa only [hx (nextBlock 0)] using hs 0)

private theorem turn_two_incoming_cases (f : Block → Bit)
    (p q : Time80 → Port) (x y : Time80 → Nat)
    (hp : Link (liftEighty p) (liftEighty x) (liftEighty (turnProfile f)))
    (hq : Link (liftEighty q) (liftEighty y) (liftEighty p)) :
    p=mergeProfile ∨ p=lowProfile ∨ p=highProfile := by
  have hs (j : Block) :
      Four (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
        (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))
        (x (index (nextBlock j) 0))
        ⟨(f j).val,1,8+(f j).val⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩ := by
    simpa only [turn_index] using blocks p _ x hp j
  have ht (j : Block) := blocks q p y hq j
  let g : Block → Bit := fun j =>
    ⟨(p (index j 1)).hi,by have hh := (hs j).2.1.1.2.1; omega⟩
  let e : Block → Bit := fun j =>
    ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
  have hx (j : Block) :=
    turn_start (f j) (g j) _ _ _ _ _ _ _ rfl
      ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
  have hc (j : Block) :=
    turn_pair_constraints (f j) (f (nextBlock j)) (g j) (g (nextBlock j)) (e j)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl
      (by simpa only [(hx (nextBlock j)).1] using hs j)
      ⟨(ht j).1,(ht j).2.1,(ht j).2.2.1⟩
  have hgdec (j : Block) : (g (nextBlock j)).val≤(g j).val := by
    have hh := (hc j).1
    have hj := (g j).isLt
    have hn := (g (nextBlock j)).isLt
    omega
  have hg := decreasing_constant g hgdec
  have words : ∃ f0 g0 : Bit, (∀ j, f j=f0) ∧ (∀ j, g j=g0) ∧
      (∀ j, (e j).val=if g0.val=0 then 1 else f0.val) := by
    rcases bit_cases (g 0) with hg0|hg1
    · have hgz (j : Block) : (g j).val=0 :=
        congrArg Fin.val ((hg j).trans hg0)
      have hfm (j : Block) : (f j).val≤(f (nextBlock j)).val := by
        have hh := (hc j).2.1 (hgz j)
        have hj := (f j).isLt
        have hn := (f (nextBlock j)).isLt
        omega
      have hf : ∀ j, f j=f 0 := turnMergeMono f hfm
      refine ⟨f 0,0,hf,(fun j => (hg j).trans hg0),?_⟩
      intro j
      change (e j).val=1
      exact (hc j).2.2.1 (hgz j)
        (congrArg Fin.val ((hf j).trans (hf (nextBlock j)).symm))
    · have hgo (j : Block) : (g j).val=1 :=
        congrArg Fin.val ((hg j).trans hg1)
      have hy (j : Block) := (hc j).2.2.2 (hgo j) (hgo (nextBlock j))
      have tail (j : Block) :=
        turn_one_tail (f (nextBlock j)) _ _ _
          (by simpa only [(hx j).2.2] using (hs j).2.2.1)
          (by simpa only [(hx (nextBlock j)).1,hgo (nextBlock j)] using (hs j).2.2.2)
      have seam (j : Block) :
          f (nextBlock (nextBlock j))=f (nextBlock j) ∧
          e (nextBlock j)=f (nextBlock j) := by
        apply turn_one_seam _ _ _ (q (index j 2)) (q (index j 3)) (y (index j 3))
        · simpa only [(hy j).2.2,(tail j).2.1] using (ht j).2.2.1
        · simpa only [(hy (nextBlock j)).1,(tail j).2.2] using (ht j).2.2.2
      have hfn (j : Block) : f (nextBlock j)=f j := by
        simpa only [next_prev] using (seam (prevBlock j)).1
      have hen (j : Block) : e j=f j := by
        simpa only [next_prev] using (seam (prevBlock j)).2
      have hfm (j : Block) : (f j).val≤(f (nextBlock j)).val :=
        Nat.le_of_eq (congrArg Fin.val (hfn j).symm)
      have hf : ∀ j, f j=f 0 := turnMergeMono f hfm
      refine ⟨f 0,1,hf,(fun j => (hg j).trans hg1),?_⟩
      intro j
      change (e j).val=(f 0).val
      exact congrArg Fin.val ((hen j).trans (hf j))
  obtain ⟨f0,g0,hf0,hg0,he0⟩ := words
  have hcase (j : Block) :=
    constant_block f0 g0 _ _ _ _ _ _ _ _
      (he0 j) (congrArg Fin.val (hg0 j))
      (by simpa only [hf0 j,hf0 (nextBlock j),(hx (nextBlock j)).1,hg0 (nextBlock j)]
        using hs j)
  have hpCase : p=caseProfile f0 g0 := by
    apply turnMergeExt
    · intro j
      change p (index j 0)=caseProfile f0 g0 (index j 0)
      simpa only [caseProfile,mergeProfile,lowProfile,highProfile,impossibleProfile,
        ports,phase_index] using (hcase j).1
    · intro j
      change p (index j 1)=caseProfile f0 g0 (index j 1)
      simpa only [caseProfile,mergeProfile,lowProfile,highProfile,impossibleProfile,
        ports,phase_index] using (hcase j).2.1
    · intro j
      change p (index j 2)=caseProfile f0 g0 (index j 2)
      simpa only [caseProfile,mergeProfile,lowProfile,highProfile,impossibleProfile,
        ports,phase_index] using (hcase j).2.2.1
    · intro j
      change p (index j 3)=caseProfile f0 g0 (index j 3)
      simpa only [caseProfile,mergeProfile,lowProfile,highProfile,impossibleProfile,
        ports,phase_index] using (hcase j).2.2.2
  rcases bit_cases f0 with rfl|rfl <;> rcases bit_cases g0 with rfl|rfl
  · exact Or.inl hpCase
  · exact Or.inr (Or.inl hpCase)
  · have hi : p=impossibleProfile := hpCase
    exact False.elim (no_impossible_incoming q y (by simpa only [hi] using hq))
  · exact Or.inr (Or.inr hpCase)

private theorem low_start (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨0,0,5⟩ ∧
      Step 1 p1 x1 x2 ⟨1,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨0,1,3⟩) : x0=5 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  omega

private theorem high_start (p0 p1 p2 : Port) (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨1,1,5⟩ ∧
      Step 1 p1 x1 x2 ⟨1,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨0,1,8⟩) : x0=17 := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  omega

private theorem low_block (z : Bit) (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat)
    (hz : p0.lo=z.val)
    (hs : Four p0 p1 p2 p3 x0 x1 x2 x3 5
      ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨0,1,3⟩ ⟨1,1,0⟩) :
    p0=⟨z.val,0,5+z.val⟩ ∧ p1=⟨1,1,0⟩ ∧
      p2=⟨1,0,9⟩ ∧ p3=⟨0,1,0⟩ := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  change l0=z.val at hz
  have hb := z.isLt
  simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega

private theorem high_block (z v : Bit) (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat)
    (hz : p0.lo=z.val) (hv : p2.lo=v.val)
    (hs : Four p0 p1 p2 p3 x0 x1 x2 x3 17
      ⟨1,1,5⟩ ⟨1,1,0⟩ ⟨0,1,8⟩ ⟨0,1,0⟩) :
    p0=⟨z.val,1,7+z.val⟩ ∧ p1=⟨0,1,0⟩ ∧
      p2=⟨v.val,0,1-v.val⟩ ∧ p3=⟨0,0,0⟩ := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  change l0=z.val at hz
  change l2=v.val at hv
  have hb := z.isLt
  have hc := v.isLt
  simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega

private theorem low_incoming (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty lowProfile)) :
    ∃ z : Block → Bit, p=lowSecond z := by
  have hs (j : Block) :
      Four (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
        (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))
        (x (index (nextBlock j) 0)) ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨0,1,3⟩ ⟨1,1,0⟩ := by
    simpa only [lowProfile,ports,phase_index] using blocks p _ x h j
  have hx (j : Block) : x (index j 0)=5 :=
    low_start _ _ _ _ _ _ _ ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
  let z : Block → Bit := fun j =>
    ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
  have hf (j : Block) := low_block (z j) _ _ _ _ _ _ _ _ rfl
    (by simpa only [hx (nextBlock j)] using hs j)
  refine ⟨z,?_⟩
  apply turnMergeExt
  · intro j
    change p (index j 0)=lowSecond z (index j 0)
    simpa only [lowSecond,ports,phase_index,block_index] using (hf j).1
  · intro j
    change p (index j 1)=lowSecond z (index j 1)
    simpa only [lowSecond,ports,phase_index,block_index] using (hf j).2.1
  · intro j
    change p (index j 2)=lowSecond z (index j 2)
    simpa only [lowSecond,ports,phase_index,block_index] using (hf j).2.2.1
  · intro j
    change p (index j 3)=lowSecond z (index j 3)
    simpa only [lowSecond,ports,phase_index,block_index] using (hf j).2.2.2

private theorem high_incoming (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty highProfile)) :
    ∃ z v : Block → Bit, p=highSecond z v := by
  have hs (j : Block) :
      Four (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
        (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))
        (x (index (nextBlock j) 0)) ⟨1,1,5⟩ ⟨1,1,0⟩ ⟨0,1,8⟩ ⟨0,1,0⟩ := by
    simpa only [highProfile,ports,phase_index] using blocks p _ x h j
  have hx (j : Block) : x (index j 0)=17 :=
    high_start _ _ _ _ _ _ _ ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
  let z : Block → Bit := fun j =>
    ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
  let v : Block → Bit := fun j =>
    ⟨(p (index j 2)).lo,by have hh := (hs j).2.2.1.1.1; omega⟩
  have hf (j : Block) := high_block (z j) (v j) _ _ _ _ _ _ _ _ rfl rfl
    (by simpa only [hx (nextBlock j)] using hs j)
  refine ⟨z,v,?_⟩
  apply turnMergeExt
  · intro j
    change p (index j 0)=highSecond z v (index j 0)
    simpa only [highSecond,ports,phase_index,block_index] using (hf j).1
  · intro j
    change p (index j 1)=highSecond z v (index j 1)
    simpa only [highSecond,ports,phase_index,block_index] using (hf j).2.1
  · intro j
    change p (index j 2)=highSecond z v (index j 2)
    simpa only [highSecond,ports,phase_index,block_index] using (hf j).2.2.1
  · intro j
    change p (index j 3)=highSecond z v (index j 3)
    simpa only [highSecond,ports,phase_index,block_index] using (hf j).2.2.2

private theorem high_second_impossible (z v : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨z.val,1,7+z.val⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨v.val,0,1-v.val⟩) : False := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases bit_cases z with rfl|rfl <;> rcases bit_cases v with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    omega

private theorem high_second_no_incoming (z v : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    ¬Link (liftEighty p) (liftEighty x) (liftEighty (highSecond z v)) := by
  intro h
  have hs := blocks p (highSecond z v) x h 0
  apply high_second_impossible (z 0) (v 0) _ _ _ _ _ _ _
  simpa only [highSecond,ports,phase_index,block_index] using
    (show Step 0 (p (index 0 0)) (x (index 0 0)) (x (index 0 1))
        (highSecond z v (index 0 0)) ∧
      Step 1 (p (index 0 1)) (x (index 0 1)) (x (index 0 2))
        (highSecond z v (index 0 1)) ∧
      Step 2 (p (index 0 2)) (x (index 0 2)) (x (index 0 3))
        (highSecond z v (index 0 2)) from ⟨hs.1,hs.2.1,hs.2.2.1⟩)

private theorem low_second_start (z : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨z.val,0,5+z.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨1,0,9⟩) :
    x0=9+9*z.val := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases bit_cases z with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    omega

private theorem low_second_pair (z Z e : Bit)
    (p0 p1 p2 p3 q0 q1 q2 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (he : p0.lo=e.val)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 (9+9*Z.val)
      ⟨z.val,0,5+z.val⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩)
    (hq : Step 0 q0 y0 y1 p0 ∧ Step 1 q1 y1 y2 p1 ∧ Step 2 q2 y2 y3 p2) :
    (z.val=0 → Z.val=0) ∧ (z.val=1 → Z.val=1 → e.val=0) ∧
      (z.val=0 → Z.val=0 → y0=0) := by
  have hx0 := low_second_start z p0 p1 p2 x0 x1 x2 x3
    ⟨hp.1,hp.2.1,hp.2.2.1⟩
  subst x0
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  rcases q0 with ⟨a0,b0,c0⟩
  rcases q1 with ⟨a1,b1,c1⟩
  rcases q2 with ⟨a2,b2,c2⟩
  change l0=e.val at he
  subst l0
  rcases bit_cases z with rfl|rfl <;> rcases bit_cases Z with rfl|rfl <;>
    rcases bit_cases e with rfl|rfl
  all_goals
    simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hp hq
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem low_second_zero_impossible
    (p0 p1 p2 p3 q0 q1 q2 q3 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 9
      ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩)
    (hq : Four q0 q1 q2 q3 y0 y1 y2 y3 0 p0 p1 p2 p3) : False := by
  have hx0 := low_second_start (0 : Bit) p0 p1 p2 x0 x1 x2 x3
    ⟨hp.1,hp.2.1,hp.2.2.1⟩
  let e : Bit := ⟨p0.lo,by have hh := hp.1.1.1; omega⟩
  have hy0 : y0=0 :=
    (low_second_pair (0 : Bit) (0 : Bit) e p0 p1 p2 p3 q0 q1 q2
      x0 x1 x2 x3 y0 y1 y2 y3 rfl hp
      ⟨hq.1,hq.2.1,hq.2.2.1⟩).2.2 rfl rfl
  subst x0
  subst y0
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  rcases q0 with ⟨a0,b0,c0⟩
  rcases q1 with ⟨a1,b1,c1⟩
  rcases q2 with ⟨a2,b2,c2⟩
  rcases q3 with ⟨a3,b3,c3⟩
  simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hp hq
  omega

private theorem low_second_one (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat)
    (he : p0.lo=0)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 18
      ⟨1,0,6⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩) :
    p0=⟨0,1,8⟩ ∧ p1=⟨0,1,0⟩ ∧ p2=⟨1,0,8⟩ ∧ p3=⟨1,0,0⟩ := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  change l0=0 at he
  simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hp
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> omega

private theorem low_second_two_incoming (z : Block → Bit)
    (p q : Time80 → Port) (x y : Time80 → Nat)
    (hp : Link (liftEighty p) (liftEighty x) (liftEighty (lowSecond z)))
    (hq : Link (liftEighty q) (liftEighty y) (liftEighty p)) :
    p=branchOneInner := by
  have hs (j : Block) :
      Four (p (index j 0)) (p (index j 1)) (p (index j 2)) (p (index j 3))
        (x (index j 0)) (x (index j 1)) (x (index j 2)) (x (index j 3))
        (x (index (nextBlock j) 0))
        ⟨(z j).val,0,5+(z j).val⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩ := by
    simpa only [lowSecond,ports,phase_index,block_index] using blocks p _ x hp j
  have ht (j : Block) := blocks q p y hq j
  have hx (j : Block) : x (index j 0)=9+9*(z j).val :=
    low_second_start (z j) _ _ _ _ _ _ _ ⟨(hs j).1,(hs j).2.1,(hs j).2.2.1⟩
  let e : Block → Bit := fun j =>
    ⟨(p (index j 0)).lo,by have hh := (hs j).1.1.1; omega⟩
  have hc (j : Block) :=
    low_second_pair (z j) (z (nextBlock j)) (e j)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl
      (by simpa only [hx (nextBlock j)] using hs j)
      ⟨(ht j).1,(ht j).2.1,(ht j).2.2.1⟩
  have hm (j : Block) : (z (nextBlock j)).val≤(z j).val := by
    have hh := (hc j).1
    have hj := (z j).isLt
    have hn := (z (nextBlock j)).isLt
    omega
  have hz := decreasing_constant z hm
  rcases bit_cases (z 0) with hz0|hz1
  · have hz' (j : Block) : z j=0 := (hz j).trans hz0
    have hy (j : Block) : y (index j 0)=0 :=
      (hc j).2.2 (congrArg Fin.val (hz' j))
        (congrArg Fin.val (hz' (nextBlock j)))
    exact False.elim (low_second_zero_impossible
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa only [hx (nextBlock 0),hz' 0,hz' (nextBlock 0)] using hs 0)
      (by simpa only [hy (nextBlock 0)] using ht 0))
  · have hz' (j : Block) : z j=1 := (hz j).trans hz1
    have he (j : Block) : (p (index j 0)).lo=0 :=
      (hc j).2.1 (congrArg Fin.val (hz' j))
        (congrArg Fin.val (hz' (nextBlock j)))
    have hf (j : Block) := low_second_one _ _ _ _ _ _ _ _ (he j)
      (by simpa only [hx (nextBlock j),hz' j,hz' (nextBlock j)] using hs j)
    apply turnMergeExt
    · intro j
      change p (index j 0)=branchOneInner (index j 0)
      simpa only [branchOneInner,predecessorProfile,phase_index] using (hf j).1
    · intro j
      change p (index j 1)=branchOneInner (index j 1)
      simpa only [branchOneInner,predecessorProfile,phase_index] using (hf j).2.1
    · intro j
      change p (index j 2)=branchOneInner (index j 2)
      simpa only [branchOneInner,predecessorProfile,phase_index] using (hf j).2.2.1
    · intro j
      change p (index j 3)=branchOneInner (index j 3)
      simpa only [branchOneInner,predecessorProfile,phase_index] using (hf j).2.2.2

/-- Four actual incoming period80 Links into the turn family force a finite
merge: the first outer profile is the A-side merge, or the third is the
original branch-one profile. The four supplied columns are not replaced. -/
theorem turn_four_incoming_merge (f : Block → Bit)
    (p1 p2 p3 p4 : Time80 → Port) (x1 x2 x3 x4 : Time80 → Nat)
    (h1 : Link (liftEighty p1) (liftEighty x1) (liftEighty (turnProfile f)))
    (h2 : Link (liftEighty p2) (liftEighty x2) (liftEighty p1))
    (h3 : Link (liftEighty p3) (liftEighty x3) (liftEighty p2))
    (h4 : Link (liftEighty p4) (liftEighty x4) (liftEighty p3)) :
    p1=mergeProfile ∨ p3=branchOneInner := by
  rcases turn_two_incoming_cases f p1 p2 x1 x2 h1 h2 with hm|hl|hh
  · exact Or.inl hm
  · obtain ⟨z,hz⟩ := low_incoming p2 x2 (by simpa only [hl] using h2)
    exact Or.inr (low_second_two_incoming z p3 p4 x3 x4
      (by simpa only [hz] using h3) h4)
  · obtain ⟨z,v,hz⟩ := high_incoming p2 x2 (by simpa only [hh] using h2)
    exact False.elim (high_second_no_incoming z v p3 x3
      (by simpa only [hz] using h3))

private theorem constant_link (p0 p1 p2 p3 q0 q1 q2 q3 : Port)
    (x0 x1 x2 x3 : Nat)
    (hs : Four p0 p1 p2 p3 x0 x1 x2 x3 x0 q0 q1 q2 q3) :
    Link (liftEighty (ports p0 p1 p2 p3))
      (liftEighty (phaseColumn x0 x1 x2 x3))
      (liftEighty (ports q0 q1 q2 q3)) := by
  have hh (i : Time80) :
      Step i.val (ports p0 p1 p2 p3 i) (phaseColumn x0 x1 x2 x3 i)
        (phaseColumn x0 x1 x2 x3 (next80 i)) (ports q0 q1 q2 q3 i) := by
    apply (phase_step _ _ _ _ _).mpr
    have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
    rcases hc with hc|hc|hc|hc
    · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
      simpa only [ports,phaseColumn,hc,hn] using hs.1
    · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
      simpa only [ports,phaseColumn,hc,hn] using hs.2.1
    · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
      simpa only [ports,phaseColumn,hc,hn] using hs.2.2.1
    · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
      simpa only [ports,phaseColumn,hc,hn] using hs.2.2.2
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have h := hh j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,
    clock,advance,h4,h2,ht] using h

/-- The merge alternative has a literal original incoming column. -/
theorem turn_merge_construct :
    Link (liftEighty mergeProfile) (liftEighty (phaseColumn 0 9 9 10))
      (liftEighty (turnProfile (fun _ => 0))) := by
  change Link (liftEighty (ports ⟨1,0,1⟩ ⟨1,0,0⟩ ⟨0,1,1⟩ ⟨0,1,0⟩))
    (liftEighty (phaseColumn 0 9 9 10))
    (liftEighty (ports ⟨0,1,8⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩))
  apply constant_link
  simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]

/-- Three literal columns return from the original B profile to the turn
family. This is a spatial Link path, not a decimal row-return certificate. -/
theorem turn_branch_one_construct :
    ∃ p q : Time80 → Port,
      Link (liftEighty branchOneInner) (liftEighty (phaseColumn 18 14 9 8))
        (liftEighty p) ∧
      Link (liftEighty p) (liftEighty (phaseColumn 5 10 2 12)) (liftEighty q) ∧
      Link (liftEighty q) (liftEighty (phaseColumn 5 14 9 12))
        (liftEighty (turnProfile (fun _ => 0))) := by
  refine ⟨lowSecond (fun _ => 1),lowProfile,?_,?_,?_⟩
  · change Link (liftEighty (ports ⟨0,1,8⟩ ⟨0,1,0⟩ ⟨1,0,8⟩ ⟨1,0,0⟩))
      (liftEighty (phaseColumn 18 14 9 8))
      (liftEighty (ports ⟨1,0,6⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩))
    apply constant_link
    simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  · change Link (liftEighty (ports ⟨1,0,6⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩))
      (liftEighty (phaseColumn 5 10 2 12))
      (liftEighty (ports ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨0,1,3⟩ ⟨1,1,0⟩))
    apply constant_link
    simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  · change Link (liftEighty (ports ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨0,1,3⟩ ⟨1,1,0⟩))
      (liftEighty (phaseColumn 5 14 9 12))
      (liftEighty (ports ⟨0,1,8⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩))
    apply constant_link
    simp [Four,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]

#print axioms turn_four_incoming_merge
#print axioms turn_merge_construct
#print axioms turn_branch_one_construct
end Rec0Rotation.CompactRootTurnMerge
