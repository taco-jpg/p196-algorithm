import CompactRootLowSecondPair
import Lean.PrivateName

/-! The original low-second zero-tail contradiction, using the SAME two
four-Step columns and the isolated pair's complete inner-port theorem. -/
namespace Rec0Rotation.CompactRootLowSecondZero
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootLowSecondPair
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "lowSecondZeroInnerData" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootLowSecondPair
    `Rec0Rotation.CompactRootLowSecondPair.inner_data))

private theorem after_zero (p : Port) (y : Nat)
    (h : Step 0 p 0 y ⟨0,0,9⟩) : y=9 := by
  have hb := h.2.2.2.2.2.2
  change 9=y at hb
  exact hb.symm

private theorem after_nine (p : Port) (y : Nat)
    (h : Step 1 p 9 y ⟨0,1,0⟩) : y=9 := by
  rcases p with ⟨lo,hi,delay⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  omega

private theorem delay_at_nine (p : Port) (y d : Nat)
    (h : Step 2 p 9 y ⟨1,0,d⟩) : d=9 := by
  have hb := h.2.2.2.2.2.2
  change d=9 at hb
  exact hb

private theorem no_zero_exit (p : Port) (y : Nat)
    (h : Step 3 p y 0 ⟨0,1,0⟩) : False := by
  rcases p with ⟨lo,hi,delay⟩
  have qa := Nat.mod_add_div (y+lo) 10
  have qb := Nat.mod_add_div (y+1) 10
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  omega

theorem low_second_zero_impossible
    (p0 p1 p2 p3 q0 q1 q2 q3 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 9
      ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩)
    (hq : Four q0 q1 q2 q3 y0 y1 y2 y3 0 p0 p1 p2 p3) : False := by
  have hlo : p0.lo<2 := by have hh := hp.1.1.1; omega
  let e : Bit := ⟨p0.lo,hlo⟩
  have hy0 : y0=0 :=
    (low_second_pair (0 : Bit) (0 : Bit) e p0 p1 p2 p3 q0 q1 q2
      x0 x1 x2 x3 y0 y1 y2 y3 rfl hp
      ⟨hq.1,hq.2.1,hq.2.2.1⟩).2.2 rfl rfl
  rcases lowSecondZeroInnerData (0 : Bit) (0 : Bit) e
      p0 p1 p2 p3 x0 x1 x2 x3 rfl hp with
    ⟨hx0,hx1,hx2,hfe,hp0,hp1,hp2,ht⟩
  have heval : e.val=0 := Nat.eq_zero_of_le_zero hfe
  have he : e=0 := Fin.ext heval
  have hport0 : p0=⟨0,0,9⟩ := by simpa [he] using hp0
  rw [hport0,hp1,hp2] at hq
  have h0 := hq.1
  rw [hy0] at h0
  have hy1 := after_zero q0 y1 h0
  have h1 := hq.2.1
  rw [hy1] at h1
  have hy2 := after_nine q1 y2 h1
  have h2 := hq.2.2.1
  rw [hy2] at h2
  have hx3 := delay_at_nine q2 y3 x3 h2
  have hp3 : p3=⟨0,1,0⟩ := by
    rcases ht with h|h|h
    · have hb : (9 : Nat)=4 := by simpa only [hx3] using h.2.1
      cases hb
    · exact h.2.2
    · have hb : (0 : Nat)=1 := h.1
      cases hb
  have h3 := hq.2.2.2
  rw [hp3] at h3
  exact no_zero_exit q3 y3 h3

end Rec0Rotation.CompactRootLowSecondZero
