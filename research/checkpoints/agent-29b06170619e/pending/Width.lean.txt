import P196.N228SpatialEightB.Caps
import P196.UniformCapAccounting.AutomaticWidth

/-! Actual spatial-eight RIGHT acceptance supplies constant free-cap width.
The existing arbitrary-frame width theorem is reused unchanged. -/
namespace N228SpatialEightB
open N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem rightFrameAt_shape (t s : Nat) :
    N76UniformCapGluing.Shape (rightFrameAt t s) := by
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hc : lowIn t s≤1 := by
    have hb := (cell_facts t (s+7)).1
    dsimp only [lowIn]
    omega
  rw [right_frame_formula]
  refine ⟨hc,hf.highIn,hf.lowHead0,hf.lowHead1,?_,hf.highRight,?_,?_⟩
  · rfl
  · simpa only [PeriodicCapGluing.rightFrame,List.length_replicate] using hf.highSum
  · simpa only [PeriodicCapGluing.rightFrame,List.length_replicate] using hf.targetSum

theorem right_cap_width (t s : Nat) (A B : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++A) (word (t+1) s++B)) :
    A.length=B.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _
    (rightFrameAt_shape t s) h
  simp only [List.length_append,word_length] at hw
  exact Nat.add_left_cancel hw

theorem rightCaps228_constant_width (R : Nat → List Nat) (s : Nat)
    (h : RightCaps228 R s) : ∀ t, t<228 → (R t).length=(R 0).length := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : t<228 := by omega
    have hw := right_cap_width t s _ _ (h t hn)
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt ht
    rw [hm] at hw
    exact hw.symm.trans (ih hn)

#print axioms right_cap_width
#print axioms rightCaps228_constant_width
end N228SpatialEightB
