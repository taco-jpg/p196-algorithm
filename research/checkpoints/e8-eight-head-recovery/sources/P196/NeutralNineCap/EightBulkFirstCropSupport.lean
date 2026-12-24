import P196.NeutralNineCap.EightBulkFirstCropLowerBound
import P196.NeutralNineCap.EightBulkShiftOneHeadSupport

/-! The actual first crop after sixteen accepted edges.
The opening lower bound and the following-block necessary support are
reused unchanged. One-edge width transport supplies the latter theorem's
nonempty source rows. Every row remains independently indexed, and both
moving crops remain inside the original complete Accept hypotheses.
No temporal return, prescribed suffix, or physical witness is asserted.
-/
namespace NeutralNineCap.EightBulkFirstCropSupport

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 4000000

def firstCropHeadSupport : List Nat :=
  [3,4,5,6,7,10,11,12,13,14,15,16]

/-- A complete sixteen-edge actual chain with initial free width at least2
has its phase8 free head in this twelve-element set. The source rows of
the second block are nonempty by the existing width theorem; no new
nonemptiness, carry choice, cap-period, or closing-edge premise is added.
This is necessary support, not a construction of any of its values. -/
theorem sixteen_edges_first_crop_head_support (R : Nat → List Nat)
    (h : ∀ t, t<16 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)))
    (hwidth : 2≤(R 0).length) :
    (R 8).headD 0 ∈ firstCropHeadSupport := by
  have hlower := EightBulkFirstCropLowerBound.opening_first_crop_ge_three
    R (fun t ht => h t (by omega)) hwidth
  have widths : ∀ t, t≤15 → (R t).length=(R 0).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hn : EightBulkRotation.next t=t+1 := by
          unfold EightBulkRotation.next
          omega
        have ha : Accept (rightFrameAt t) (word t++R t)
            (word (EightBulkRotation.next t)++R (t+1)) := by
          simpa only [hn] using h t (by omega)
        exact (EightBulkSmallCaps.accepted_cap_length_all t _ _ ha).trans
          (ih (by omega))
  have hsecond : ∀ i, i<8 → Accept (rightFrameAt (8+i))
      (word (8+i)++R (8+i)) (word (9+i)++R (9+i)) := by
    intro i hi
    have hn : 8+i+1=9+i := by omega
    simpa only [hn] using h (8+i) (by omega)
  have hne : ∀ i, i<8 → R (8+i)≠[] := by
    intro i hi hempty
    have hw := widths (8+i) (by omega)
    rw [hempty,List.length_nil] at hw
    omega
  have hsupport := EightBulkShiftOneHeadSupport.actual_head_support R hsecond hne
  simp only [EightBulkShiftOneHeadSupport.headSupport,List.mem_cons,
    List.not_mem_nil,or_false] at hsupport
  simp only [firstCropHeadSupport,List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms sixteen_edges_first_crop_head_support

end NeutralNineCap.EightBulkFirstCropSupport
