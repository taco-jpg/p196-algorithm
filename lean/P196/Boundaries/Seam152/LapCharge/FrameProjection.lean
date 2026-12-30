import P196.Boundaries.Seam152.LapCharge.LapCharge
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourFrames

/-! Project the existing literal frame table onto the recovered mod9 port
table. The imported frame theorem identifies every entry with the original
checker. No width-four premise is used here. -/
namespace N152LapCharge.Physical

open N76CycleLift N76Construction

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def framePorts (f : WidthFour.Frame) : Ports := {
  inlet := (f.lowIn : Int) + f.highIn
  lo0 := (f.lowHead0.sum : Int) + f.highRight0.sum
  lo1 := (f.lowHead1.sum : Int) + f.highRight1.sum
  hi0 := f.highLeft0.sum
  hi1 := f.highLeft1.sum
  out := (f.targetLeft.sum : Int) + f.targetRight.sum
  prefix0 := f.prefix0
  prefix1 := f.prefix1
  suffix0 := f.suffix0
  suffix1 := f.suffix1
}

private theorem stored_frame_projection : ∀ t : Fin 76,
    framePorts (WidthFour.frames.getD t.val (WidthFour.actualFrame 0)) = row t := by
  decide +kernel

theorem actual_frame_projection (t : Fin 76) :
    framePorts (WidthFour.actualFrame t.val) = row t := by
  rw [WidthFour.frames_checked t]
  exact stored_frame_projection t

theorem actual_port_sums (t : Fin 76) (a b : Fin 2) :
    (lowInlet t.val : Int) + highInlet t.val 0 = (row t).inlet ∧
    (lowHead t.val a.val).sum + ((highRight t.val a.val).sum : Int) =
      (if a.val = 0 then (row t).lo0 else (row t).lo1) ∧
    ((highLeft t.val b.val).sum : Int) =
      (if b.val = 0 then (row t).hi0 else (row t).hi1) ∧
    (targetLeft t.val).sum + ((targetRight t.val).sum : Int) = (row t).out := by
  rw [← actual_frame_projection t]
  have ha : a.val = 0 ∨ a.val = 1 := by have h := a.isLt; omega
  have hb : b.val = 0 ∨ b.val = 1 := by have h := b.isLt; omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [framePorts, WidthFour.actualFrame, ha, hb, ite_true,
      Nat.one_ne_zero, ite_false, and_self]

theorem actual_port_guards (t : Fin 76) (a b : Fin 2) :
    portOK (row t) a b = true ↔
      suffixMatches t.val a.val ∧ prefixMatches t.val b.val := by
  rw [← actual_frame_projection t]
  have ha : a.val = 0 ∨ a.val = 1 := by have h := a.isLt; omega
  have hb : b.val = 0 ∨ b.val = 1 := by have h := b.isLt; omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [portOK, framePorts, WidthFour.actualFrame, ha, hb]

#print axioms actual_frame_projection
#print axioms actual_port_sums
#print axioms actual_port_guards
end N152LapCharge.Physical
