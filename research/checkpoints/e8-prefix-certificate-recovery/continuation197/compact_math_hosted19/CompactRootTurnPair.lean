import CompactRootTurnStart

/-! The original two-column Turn obligation, with its inner-port equations
proved before the three outer Steps are expanded. No temporal seam is removed. -/
namespace Rec0Rotation.CompactRootTurnPair
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootTurnStart
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def Four (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 x4 : Nat)
    (q0 q1 q2 q3 : Port) : Prop :=
  Step 0 p0 x0 x1 q0 ∧ Step 1 p1 x1 x2 q1 ∧
  Step 2 p2 x2 x3 q2 ∧ Step 3 p3 x3 x4 q3

private theorem bit_cases (b : Bit) : b=0 ∨ b=1 := by
  have h : b.val=0 ∨ b.val=1 := by have := b.isLt; omega
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem port_zero (f g e : Bit) (p : Port)
    (he : p.lo=e.val)
    (h : Step 0 p (5*g.val+9*f.val) (9+5*g.val) ⟨f.val,1,8+f.val⟩) :
    p=⟨e.val,f.val,5*g.val+9*f.val+e.val-10*f.val⟩ ∧ f.val≤g.val+e.val := by
  rcases p with ⟨lo,hi,delay⟩
  change lo=e.val at he
  subst lo
  rcases bit_cases f with rfl|rfl <;> rcases bit_cases g with rfl|rfl <;>
    rcases bit_cases e with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  all_goals
    refine ⟨?_,?_⟩
    · congr 1 <;> omega
    · omega

private theorem port_one (g : Bit) (p : Port)
    (hg : p.hi=g.val)
    (h : Step 1 p (9+5*g.val) 9 ⟨1,0,0⟩) :
    p=⟨1,g.val,0⟩ := by
  rcases p with ⟨lo,hi,delay⟩
  change hi=g.val at hg
  subst hi
  rcases bit_cases g with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h <;>
      congr 1 <;> omega

private theorem port_two (p : Port) (x3 : Nat)
    (h : Step 2 p 9 x3 ⟨0,1,0⟩) :
    p=⟨0,1,x3-9⟩ ∧ 9≤x3 := by
  rcases p with ⟨lo,hi,delay⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  refine ⟨?_,?_⟩
  · congr 1 <;> omega
  · omega

private theorem tail_values (F G : Bit) (p : Port) (x3 : Nat)
    (hl : 9≤x3)
    (h : Step 3 p x3 (5*G.val+9*F.val) ⟨1,0,0⟩) :
    (G.val=0 ∧ F.val=0 ∧ x3=10) ∨
    (G.val=1 ∧ F.val=0 ∧ x3=12) ∨
    (G.val=1 ∧ F.val=1 ∧ x3=17) ∨
    (G.val=0 ∧ F.val=1 ∧ (x3=9 ∨ x3=14)) := by
  rcases p with ⟨lo,hi,delay⟩
  rcases bit_cases F with rfl|rfl <;> rcases bit_cases G with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h ⊢ <;> omega

theorem turn_pair_constraints (f F g G e : Bit)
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
  have hp0 := port_zero f g e p0 he hp.1
  have hp1 := port_one g p1 hg hp.2.1
  have hp2 := port_two p2 x3 hp.2.2.1
  have ht := tail_values F G p3 x3 hp2.2 hp.2.2.2
  have hfe := hp0.2
  rw [hp0.1,hp1,hp2.1] at hq
  clear hp hp0 hp1 hp2 he hg
  rcases q0 with ⟨a0,b0,c0⟩
  rcases q1 with ⟨a1,b1,c1⟩
  rcases q2 with ⟨a2,b2,c2⟩
  rcases bit_cases f with rfl|rfl <;> rcases bit_cases F with rfl|rfl <;>
    rcases bit_cases g with rfl|rfl <;> rcases bit_cases G with rfl|rfl <;>
    rcases bit_cases e with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hq ht hfe ⊢ <;>
      omega

end Rec0Rotation.CompactRootTurnPair
