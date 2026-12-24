import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Dynamics
import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth

/-! Reuse the checked literal window width theorem for resetting-tile caps
at arbitrary return periods. Fixed-width root enumeration imposes no extra
width restriction when the prescribed bulk words have constant length. -/
namespace PeriodicCapReturn.Dynamics
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem highPort_bound (W : ResetTile) : W.highPort≤1 := by
  have h : W.first≤18 := W.bound _ (by rw [W.head_form]; simp)
  unfold ResetTile.highPort
  omega

private theorem lowPort_bound (W : ResetTile) : W.lowPort≤1 := by
  have h : W.last≤18 := W.bound _ (by rw [W.last_form]; simp)
  unfold ResetTile.lowPort
  omega

theorem left_shape (W : Nat → ResetTile) (t : Nat) :
    Shape (ResetTiles.leftFrameAt W t) := by
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  refine ⟨hf.lowIn,highPort_bound _,rfl,rfl,?_,?_,?_,?_⟩
  · exact hf.highLeft
  · rfl
  · simpa only [ResetTiles.leftFrameAt,PeriodicCapGluing.leftFrame,List.length_replicate] using hf.highSum
  · simpa only [ResetTiles.leftFrameAt,PeriodicCapGluing.leftFrame,List.length_replicate] using hf.targetSum

theorem right_shape (W : Nat → ResetTile) (t : Nat) :
    Shape (ResetTiles.rightFrameAt W t) := by
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  refine ⟨lowPort_bound _,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · rfl
  · simpa only [ResetTiles.rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using hf.highSum
  · simpa only [ResetTiles.rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate] using hf.targetSum

theorem step_preserves_width (left : Bool) (f : Frame) (W V Q Z : List Nat)
    (hf : Shape f) (hWV : W.length=V.length)
    (h : step left f W V Q=some Z) : Q.length=Z.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ hf
    ((step_eq_some_iff _ _ _ _ _ _).mp h)
  cases left <;> simp only [join,Bool.false_eq_true,if_false,if_true,List.length_append] at hw <;> omega

theorem left_caps_constant_width (period : Nat) (W : Nat → ResetTile)
    (hW : ∀ t, (W t).word.length=(W (t+1)).word.length)
    (P : Nat → List Nat) (h : LeftCaps period W P) (t : Nat) (ht : t<period) :
    (P t).length=(P 0).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : t<period := by omega
    have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ (left_shape W t) (h t hprev)
    simp only [List.length_append,Nat.mod_eq_of_lt ht] at hw
    have hb := hW t
    have hp := ih hprev
    omega

theorem right_caps_constant_width (period : Nat) (W : Nat → ResetTile)
    (hW : ∀ t, (W t).word.length=(W (t+1)).word.length)
    (R : Nat → List Nat) (h : RightCaps period W R) (t : Nat) (ht : t<period) :
    (R t).length=(R 0).length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : t<period := by omega
    have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ (right_shape W t) (h t hprev)
    simp only [List.length_append,Nat.mod_eq_of_lt ht] at hw
    have hb := hW t
    have hp := ih hprev
    omega

#print axioms left_shape
#print axioms right_shape
#print axioms step_preserves_width
#print axioms left_caps_constant_width
#print axioms right_caps_constant_width
end PeriodicCapReturn.Dynamics
