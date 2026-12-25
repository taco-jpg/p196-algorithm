import P196.FoldedDFAMonitor.AnchoredReachableOrder.OriginalInvariant
import P196.FoldedDFAMonitor.AnchoredSuccessorOrder.PrefixSeen

/-! The same reachable-normal representative satisfies the existing
fixed380 anchor prefix clauses. No intersection of separate existential
normal forms is used. The three reachable-order modules stay unchanged. -/
namespace Agent104.DFASafety.AnchoredReachableOrder
open Agent107.FoldedDFA Agent107.FoldedTransducer
open AnchoredSuccessorOrder TwentyOneStateLowerBound
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Restrict the reachable scan to its first380 positions. Any earlier
witness supplied by the long scan is still inside that same prefix. -/
theorem reachable_order_implies_anchor_order {N K : Nat} (M : DFA N)
    (hN : 20 ≤ N) (h : ReachableNormal M K) : Ordered M hN := by
  intro i hi
  have hbound : 380 ≤ 19 * K := Nat.mul_le_mul_left 19 h.lower
  let ii : Fin (19 * K) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbound⟩
  have hscan : scanBelow M K h.upper ii = anchoredSuccessor M hN i := rfl
  have hi' : 20 < (scanBelow M K h.upper ii).val := by
    rw [hscan]
    exact hi
  obtain ⟨j, hj, he⟩ := h.ordered ii hi'
  have hj' : j.val < i.val := by
    change j.val < i.val at hj
    exact hj
  let jj : Fin 380 := ⟨j.val, Nat.lt_trans hj' i.isLt⟩
  refine ⟨jj, hj', ?_⟩
  change (scanBelow M K h.upper j).val + 1 =
    (scanBelow M K h.upper ii).val
  exact he

/-- Reuse the accepted prefix-seen equivalence for this very same DFA. -/
theorem reachable_order_has_prefixSeen {N K : Nat} (M : DFA N)
    (hN : 20 ≤ N) (h : ReachableNormal M K) :
    ∃ seen, PrefixSeenConstraints (anchoredSuccessor M hN) seen :=
  (original_ordered_iff_prefixSeenConstraints M hN).1
    (reachable_order_implies_anchor_order M hN h)

/-- One original-language-equivalent representative satisfies both the
new reachable-prefix normal form and the old fixed380 prefix-seen block.
The original Closed/Safe/seed premises are sufficient; no reachability or
all-states-used premise is added. -/
theorem exists_joint_reachable_prefixSeen_normal_form {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ R : DFA N, ∃ K : Nat, ∃ hN : 20 ≤ N, ∃ seen : Nat → Fin N → Prop,
      Closed R ∧ Safe R ∧ R.accepts ⟨[7], some 18⟩ ∧
      NativeAnchorLabelsN R ∧ ReachableNormal R K ∧
      PrefixSeenConstraints (anchoredSuccessor R hN) seen ∧
      (∀ w : Word, R.accepts w ↔ M.accepts w) := by
  obtain ⟨R, K, hrc, hrs, hseedR, hlR, hn, hlang⟩ :=
    exists_original_reachable_normal_form M hc hs hseed
  have hN : 20 ≤ N := Nat.le_trans hn.lower hn.upper
  obtain ⟨seen, hseen⟩ := reachable_order_has_prefixSeen R hN hn
  exact ⟨R, K, hN, seen, hrc, hrs, hseedR, hlR, hn, hseen, hlang⟩

#print axioms reachable_order_implies_anchor_order
#print axioms reachable_order_has_prefixSeen
#print axioms exists_joint_reachable_prefixSeen_normal_form
end Agent104.DFASafety.AnchoredReachableOrder
