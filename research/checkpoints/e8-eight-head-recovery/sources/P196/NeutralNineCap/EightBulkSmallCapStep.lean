import P196.NeutralNineCap.EightBulkMass
import P196.UniformCapGluing.SixChecker
import P196.N152CarrySeparation.RenewalPrefixBarrier

/-! Exact deterministic right-cap successor for the first five physical
edges of the existing eight-cell bulk. The original complete Boolean
acceptance checker and the existing accepted-length theorem are reused.
No scalar, normalizer, or suffix classification is reproved.
-/
namespace NeutralNineCap.EightBulkSmallCaps

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Only the five actual frame geometries and bulk lengths are evaluated. -/
theorem first_five_geometry : ∀ t : Fin 5,
    RenewalPrefixBarrier.Geometry (rightFrameAt t.val) ∧
    (word (EightBulkRotation.next t.val)).length=(word t.val).length := by
  decide +kernel

/-- Width preservation is an application of the existing literal theorem. -/
theorem accepted_cap_length (t : Nat) (ht : t<5) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z)) : Z.length=R.length := by
  have hg := first_five_geometry ⟨t,ht⟩
  have hw := RenewalPrefixBarrier.accepted_length (rightFrameAt t)
    (word t++R) (word (EightBulkRotation.next t)++Z) hg.1 ha
  simp only [List.length_append] at hw
  have hl : (word (EightBulkRotation.next t)).length=(word t).length := hg.2
  rw [hl] at hw
  exact Nat.add_left_cancel hw

/-- Remove the exact target prefix and the next bulk word, then retain
the width forced by acceptance. No physical predicate is approximated. -/
def selected (t : Nat) (R : List Nat) : List Nat :=
  ((frameWindow (rightFrameAt t) (word t++R)).drop
    ((rightFrameAt t).targetLeft.length+
      (word (EightBulkRotation.next t)).length)).take R.length

theorem selected_of_accept (t : Nat) (ht : t<5) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z)) : selected t R=Z := by
  have hl := accepted_cap_length t ht R Z ha
  unfold selected
  rw [ha.2.2.1,← hl]
  simp only [List.append_assoc]
  rw [← List.append_assoc (rightFrameAt t).targetLeft
    (word (EightBulkRotation.next t)) (Z++(rightFrameAt t).targetRight)]
  rw [← List.length_append]
  simp

/-- The selected row is returned only when the existing complete
acceptance checker validates both normalizations and all actual guards. -/
def step (t : Nat) (R : List Nat) : Option (List Nat) :=
  let Z := selected t R
  if N76UniformCapGluing.acceptB (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z) then some Z else none

theorem step_of_accept (t : Nat) (ht : t<5) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z)) : step t R=some Z := by
  have hs := selected_of_accept t ht R Z ha
  have hb := (N76UniformCapGluing.acceptB_iff _ _ _).mpr ha
  simp [step,hs,hb]

#print axioms first_five_geometry
#print axioms accepted_cap_length
#print axioms selected_of_accept
#print axioms step_of_accept

end NeutralNineCap.EightBulkSmallCaps
