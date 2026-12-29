import ActualCofinalRecurrence
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat}

/-- The hypothetical original DFA itself is a finite observer, so
    self factoring is tautological, without an arbitrary memory
    factorization assumption or a positive cutoff. -/
theorem self_tail_action_refines (M : DFA J) (B : Nat) : TailActionRefines M M B := by
  intro u v _ _ _ huc _ hm
  unfold DFA.accepts
  rw [hm,huc]

theorem original_accepts_inside_hc (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) : Includes M hcProfile := by
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  exact fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))

theorem denied_hc_action_fiber_rejected (G : DFA K) (M : DFA J)
    (B : Nat) (hsub : Includes M hcProfile) (b : ActionTailVertex K)
    (hd : allowed hcProfile b.1=false) :
    ActionFiberRejected G M B b.1 b.2.1 b.2.2 := by
  intro u hu hq huc _ _ ha
  exact Bool.false_ne_true (hd.symm.trans
    (long_allowed hcProfile M B b.1 hsub ⟨u,hu,hq,huc,ha⟩))

/-- Unrestricted hypothetical original Closed/Safe/seed DFA: its
    actually cofinal source observations cannot reach any denied
    full-HC cell via ANY finite sequence of genuine original Links
    preserving the chosen observation fiber, even at cutoff zero.
    This uses M itself as observer, not a guessed observer family. -/
theorem arbitrary_dfa_actual_cofinal_kernel (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {a b : ActionTailVertex J} (ha : ActualCofinalVertex M a)
    (hp : ActionTailPath M 0 a b) :
    allowed hcProfile b.1=true := by
  by_cases hd : allowed hcProfile b.1=false
  · exact False.elim (cofinal_actual_cannot_reach_rejected M M 0 hc hs
      (self_tail_action_refines M 0) ha hp
      (denied_hc_action_fiber_rejected M M 0 (original_accepts_inside_hc M hc hsafe hs) b hd))
  · cases h : allowed hcProfile b.1
    · exact False.elim (hd h)
    · rfl

/-- A nonempty internally mutually reachable ACTUAL cofinal region
    in the exact physical observation kernel of any hypothetical
    original Closed/Safe/seed DFA. To get an unrestricted contradiction
    one must exclude all such regions for every possible finite M;
    merely a selected forbidden cell does not supply that exclusion. -/
theorem arbitrary_dfa_nonempty_actual_recurrence_kernel (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ a, ActualCofinalVertex M a ∧
      (∀ b, ActualCofinalVertex M b → ActualCofinalPath M a b ∧ ActualCofinalPath M b a) ∧
      (∀ b, ActionTailPath M 0 a b → allowed hcProfile b.1=true) := by
  obtain ⟨a,ha,hscc⟩ := actual_cofinal_nonempty_scc M
  exact ⟨a,ha,hscc,fun b hb => arbitrary_dfa_actual_cofinal_kernel M hc hsafe hs ha hb⟩

/-- Exact missing-condition theorem for the all-positive-modulus
    restricted observer. A genuinely cofinal actual occurrence in
    the selected HC predecessor would eliminate ANY factoring cutoff.
    This explicitly assumes the currently unproved actual recurrence. -/
theorem no_original_hc_weightedMod_if_cofinal_pred
    (m : Nat) (hm : 0<m) (M : DFA J) (B : Nat)
    (hobs : TailActionRefines (h34MGroup m hm) M B)
    (ha : CofinalActual hcProfile h3iPred) :
    Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  obtain ⟨t,ht,hq,huc⟩ := ha B
  exact hM_pred_pointwise m hm M B hc hsafe hs hobs
    (parityOf (actualWord t).pairs.length)
    ((h34MGroup m hm).run (h34MGroup m hm).start (actualWord t).pairs)
    (actualWord t) ht hq huc rfl rfl (actual_accepts_every M hc hs t)

/-- Equivalently, any hypothetical DFA obeying that restricted
    factorization requires eventual actual avoidance of the selected
    predecessor cell (literal widths keep increasing without bound).
    This is a necessary condition, not an observed recurrence proof. -/
theorem restricted_weightedMod_eventual_actual_avoidance
    (m : Nat) (hm : 0<m) (M : DFA J) (B : Nat)
    (hobs : TailActionRefines (h34MGroup m hm) M B)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ T, ∀ t, T≤t → (actualObservation (h34MGroup m hm) t).1≠h3iPred := by
  obtain ⟨T,hT⟩ := actual_long_pairs B
  refine ⟨T,?_⟩
  intro t ht he
  obtain ⟨hq,huc,hur,hug⟩ := actualObservation_spec (h34MGroup m hm) t
  rw [he] at hq huc
  exact hM_pred_pointwise m hm M B hc hsafe hs hobs
    (actualObservation (h34MGroup m hm) t).2.1 (actualObservation (h34MGroup m hm) t).2.2
    (actualWord t) (Nat.le_trans (Nat.le_of_lt hT) (actual_pairs_width_mono T t ht))
    hq huc hur hug (actual_accepts_every M hc hs t)

#print axioms self_tail_action_refines
#print axioms original_accepts_inside_hc
#print axioms denied_hc_action_fiber_rejected
#print axioms arbitrary_dfa_actual_cofinal_kernel
#print axioms arbitrary_dfa_nonempty_actual_recurrence_kernel
#print axioms no_original_hc_weightedMod_if_cofinal_pred
#print axioms restricted_weightedMod_eventual_actual_avoidance
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
