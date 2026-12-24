import P196.UniformCapLeftTailDynamics.Phase0RootFifteenMerge
import P196.UniformCapLeftTailDynamics.LeftForwardCheck

/-! Finite forward transport through the exact phase-zero same-target
identity. The modified initial word is not asserted to return: at the
full horizon228, the final word is the original actual high root. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The lower initial word follows the same actual accepted forward
rows after its first edge. Every original guard, border and crop remains
present. No returning-cap premise is introduced for the lower word. -/
theorem returning_left_root_fifteen_merged_survives
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,9,15,6,2])
    (n : Nat) (hn : n≤228) :
    leftSurvivesB 0 0 (P++[18,0,6,6,2]) n=true := by
  have hc0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at hc0
  rw [hroot] at hc0
  have hhigh : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[18,9,15,6,2,2,2]) (Q 1++[4,4]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hc0
  have hlow := (phase0_root_fifteen_same_target P (Q 1++[4,4])).mp hhigh
  have hfirst : leftCapStep 0 0 (P++[18,0,6,6,2]) (Q 1) := by
    change Accept (leftFrame (tableFrame 0) 0 2 4)
      ((P++[18,0,6,6,2])++[2,2]) (Q 1++[4,4])
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hlow
  let W : Nat → List Nat :=
    fun i => if i=0 then P++[18,0,6,6,2] else Q (i%228)
  change leftSurvivesB 0 0 (W 0) n=true
  apply left_survives_of_actual 0 0 n W
  intro i hi
  by_cases he : i=0
  · subst i
    change leftCapStep 0 0 (P++[18,0,6,6,2]) (Q 1)
    exact hfirst
  · have hnext : i+1≠0 := Nat.succ_ne_zero i
    simpa only [Nat.zero_add,W,if_neg he,if_neg hnext] using
      h i (Nat.lt_of_lt_of_le hi hn)

#print axioms returning_left_root_fifteen_merged_survives
end UniformCapLeftTailDynamics
