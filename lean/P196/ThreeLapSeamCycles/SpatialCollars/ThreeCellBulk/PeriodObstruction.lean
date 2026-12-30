import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.Caps

/-! An original physical LEFT prefix guard distinguishes phases11 and125.
Their bulk data agree, but their required actual high exits are opposite.
This excludes the repeated114 subclass at every finite free-cap width. -/
namespace N228SpatialThreeBulk
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Identical free cap words cannot pass both actual physical phases.
The targets are arbitrary, so no crop equality or temporal return is assumed. -/
theorem left_phase11_phase125_distinct
    (s : Nat) (P Q Z V : List Nat)
    (h11 : Accept (leftFrameAt 11 s) (P++word 11 s) Z)
    (h125 : Accept (leftFrameAt 125 s) (Q++word 125 s) V) :
    P≠Q := by
  intro hp
  have ha := h11.2.1
  have hb := h125.2.1
  rw [← hp] at hb
  change (if exitCarry (P++word 11 s).reverse (highIn 11 s)=0
    then false else true)=true at ha
  change (if exitCarry (P++word 125 s).reverse (highIn 125 s)=0
    then true else false)=true at hb
  have hw : word 125 s=word 11 s := rfl
  have hc : highIn 125 s=highIn 11 s := rfl
  rw [hw,hc] at hb
  by_cases he : exitCarry (P++word 11 s).reverse (highIn 11 s)=0
  · simp only [he,ite_true,Bool.false_eq_true] at ha
  · simp only [he,ite_false,Bool.false_eq_true] at hb

/-- Every original228-edge LEFT cap stream has different free words at
phases11 and125. Width and nonemptiness are unrestricted. -/
theorem leftCaps228_phase11_ne125 (P : Nat → List Nat) (s : Nat)
    (h : LeftCaps228 P s) : P 11≠P 125 :=
  left_phase11_phase125_distinct s (P 11) (P 125) _ _
    (h 11 (by decide)) (h 125 (by decide))

/-- A114-periodic LEFT stream cannot satisfy all228 original physical checks. -/
theorem leftCaps228_not_period114 (P : Nat → List Nat) (s : Nat)
    (h : LeftCaps228 P s) :
    ¬ (∀ t, t<114 → P (t+114)=P t) := by
  intro hp
  exact leftCaps228_phase11_ne125 P s h (hp 11 (by decide)).symm

theorem no_repeated114_left (P : Nat → List Nat) (s : Nat) :
    ¬ LeftCaps228 (fun t=>P (t%114)) s := by
  intro h
  exact leftCaps228_phase11_ne125 (fun t=>P (t%114)) s h rfl

#print axioms left_phase11_phase125_distinct
#print axioms leftCaps228_phase11_ne125
#print axioms leftCaps228_not_period114
#print axioms no_repeated114_left
end N228SpatialThreeBulk

