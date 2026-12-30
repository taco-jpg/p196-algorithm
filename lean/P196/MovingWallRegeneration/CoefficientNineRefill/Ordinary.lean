import P196.MovingWallRegeneration.CoefficientNineRefill.Refill
import P196.MovingWallRegeneration.MovingRecharge.Ordinary

/-! Ordinary decimal meaning of the specified two-tile refund source.
This uses the existing full variable-cut checker and its soundness theorem.
Production of the source by a later returning orbit is not asserted. -/
namespace V3NineRefill.Ordinary
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- The specified refill cap gives an actual ordinary decimal step, with
outer count a fixed and inner count k+pC(t). No further source is supplied. -/
theorem ordinary_refill_step (t d q a k : Nat) (A : List Nat)
    (ht : t % 6 = 0) (hd : d ≤ 7) (hA : ∀ x ∈ A, x ≤ 18)
    (hin : lowCarry t A = 1) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ¬ IsPal 10 (val 10 (mwtm (B t) (U t)
      (word A (q + 1) (nineRefillSource d)) (V t) (C t) a k)) ∧
    step 10 (val 10 (mwtm (B t) (U t)
      (word A (q + 1) (nineRefillSource d)) (V t) (C t) a k)) =
      val 10 (mwtm (B (t + 1)) (U (t + 1))
        (word (leftEven t A 1 0) q (nineEntryTarget d))
        (V (t + 1)) (C (t + 1)) a (k + pC t)) := by
  have hR : ∀ x ∈ nineRefillSource d, x ≤ 18 := by
    intro x hx
    simp only [nineRefillSource, nineEntrySource, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  have hJ := V3MovingRecharge.word_bound A (nineRefillSource d) (q + 1) hA hR
  have he := (trim_edge_iff_junction t 2 _ _ hJ).2
    (nine_refill_complete_splice t d q A ht hd hJ hin)
  have hs := mwedge_step he a k ha hk
  have ha' : a + 1 + 1 - 2 = a := by omega
  have hk' : k + 2 + pC t - 2 = k + pC t := by omega
  simpa only [trimEdge, edge, ha', hk'] using hs

#print axioms ordinary_refill_step
end V3NineRefill.Ordinary
