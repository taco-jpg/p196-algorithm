import CompactRootLowSecondStart

/-! The original low-second pair obligation. The actual inner four-Step
column is first reduced to complete ports, including e <= z and its tail. -/
namespace Rec0Rotation.CompactRootLowSecondPair
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootLowSecondStart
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

private theorem middle_two (p : Port) (x2 x3 : Nat)
    (h : Step 2 p x2 x3 ⟨1,0,9⟩) :
    x2=9 ∧ p=⟨1,0,x3⟩ ∧ x3≤9 := by
  rcases p with ⟨lo,hi,delay⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  have hx : x2=9 := by omega
  subst x2
  have hl : lo=1 := by omega
  subst lo
  have hh : hi=0 := by omega
  subst hi
  refine ⟨rfl,?_,?_⟩
  · congr 1 <;> omega
  · omega

private theorem middle_one (p : Port) (x1 : Nat)
    (h : Step 1 p x1 9 ⟨1,1,0⟩) :
    x1=14 ∧ p=⟨0,1,0⟩ := by
  rcases p with ⟨lo,hi,delay⟩
  have qa := Nat.mod_add_div (x1+lo) 10
  have qb := Nat.mod_add_div (x1+1) 10
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  have hx : x1=14 := by omega
  subst x1
  refine ⟨rfl,?_⟩
  congr 1 <;> omega

private theorem port_zero (z e : Bit) (p : Port) (he : p.lo=e.val)
    (h : Step 0 p (9+9*z.val) 14 ⟨z.val,0,5+z.val⟩) :
    p=⟨e.val,z.val,9-z.val+e.val⟩ ∧ e.val≤z.val := by
  rcases p with ⟨lo,hi,delay⟩
  change lo=e.val at he
  subst lo
  rcases bit_cases z with rfl|rfl <;> rcases bit_cases e with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  all_goals
    refine ⟨?_,?_⟩
    · congr 1 <;> omega
    · omega

private theorem tail (Z : Bit) (p : Port) (x3 : Nat) (hx : x3≤9)
    (h : Step 3 p x3 (9+9*Z.val) ⟨0,1,0⟩) :
    (Z.val=0 ∧ x3=4 ∧ p=⟨0,0,0⟩) ∨
    (Z.val=0 ∧ x3=9 ∧ p=⟨0,1,0⟩) ∨
    (Z.val=1 ∧ x3=8 ∧ p=⟨1,0,0⟩) := by
  rcases p with ⟨lo,hi,delay⟩
  have hZ := Z.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  have hc :
      (Z.val=0 ∧ x3=4 ∧ lo=0 ∧ hi=0) ∨
      (Z.val=0 ∧ x3=9 ∧ lo=0 ∧ hi=1) ∨
      (Z.val=1 ∧ x3=8 ∧ lo=1 ∧ hi=0) := by
    rcases bit_cases Z with rfl|rfl
    all_goals
      by_cases h9 : x3=9
      · subst x3
        simp at h ⊢ <;> omega
      · have hlt : x3+1<10 := by omega
        have hleft : x3+lo<10 := by omega
        simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt hleft] at h ⊢ <;> omega
  rcases hc with ⟨hZ,hx,hl,hh⟩|⟨hZ,hx,hl,hh⟩|⟨hZ,hx,hl,hh⟩
  · exact Or.inl ⟨hZ,hx,by congr 1 <;> omega⟩
  · exact Or.inr (Or.inl ⟨hZ,hx,by congr 1 <;> omega⟩)
  · exact Or.inr (Or.inr ⟨hZ,hx,by congr 1 <;> omega⟩)

private theorem inner_data (z Z e : Bit)
    (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) (he : p0.lo=e.val)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 (9+9*Z.val)
      ⟨z.val,0,5+z.val⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩) :
    x0=9+9*z.val ∧ x1=14 ∧ x2=9 ∧ e.val≤z.val ∧
    p0=⟨e.val,z.val,9-z.val+e.val⟩ ∧ p1=⟨0,1,0⟩ ∧ p2=⟨1,0,x3⟩ ∧
    ((Z.val=0 ∧ x3=4 ∧ p3=⟨0,0,0⟩) ∨
     (Z.val=0 ∧ x3=9 ∧ p3=⟨0,1,0⟩) ∨
     (Z.val=1 ∧ x3=8 ∧ p3=⟨1,0,0⟩)) := by
  have hx0 := low_second_start z p0 p1 p2 x0 x1 x2 x3
    ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have m2 := middle_two p2 x2 x3 hp.2.2.1
  have h1 := hp.2.1
  rw [m2.1] at h1
  have m1 := middle_one p1 x1 h1
  have h0 := hp.1
  rw [hx0,m1.1] at h0
  have m0 := port_zero z e p0 he h0
  have ht := tail Z p3 x3 m2.2.2 hp.2.2.2
  exact ⟨hx0,m1.1,m2.1,m0.2,m0.1,m1.2,m2.2.1,ht⟩

theorem low_second_pair (z Z e : Bit)
    (p0 p1 p2 p3 q0 q1 q2 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (he : p0.lo=e.val)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 (9+9*Z.val)
      ⟨z.val,0,5+z.val⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩)
    (hq : Step 0 q0 y0 y1 p0 ∧ Step 1 q1 y1 y2 p1 ∧ Step 2 q2 y2 y3 p2) :
    (z.val=0 → Z.val=0) ∧ (z.val=1 → Z.val=1 → e.val=0) ∧
      (z.val=0 → Z.val=0 → y0=0) := by
  rcases inner_data z Z e p0 p1 p2 p3 x0 x1 x2 x3 he hp with
    ⟨hx0,hx1,hx2,hfe,hp0,hp1,hp2,ht⟩
  have hv : (Z.val=0 ∧ x3=4) ∨ (Z.val=0 ∧ x3=9) ∨ (Z.val=1 ∧ x3=8) := by
    rcases ht with h|h|h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)
  rw [hp0,hp1,hp2] at hq
  clear hp he hx0 hx1 hx2 hp0 hp1 hp2 ht
  rcases q0 with ⟨a0,b0,c0⟩
  rcases q1 with ⟨a1,b1,c1⟩
  rcases q2 with ⟨a2,b2,c2⟩
  rcases bit_cases z with rfl|rfl <;> rcases bit_cases Z with rfl|rfl <;>
    rcases bit_cases e with rfl|rfl
  all_goals
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hq hv hfe ⊢ <;>
      omega

end Rec0Rotation.CompactRootLowSecondPair
