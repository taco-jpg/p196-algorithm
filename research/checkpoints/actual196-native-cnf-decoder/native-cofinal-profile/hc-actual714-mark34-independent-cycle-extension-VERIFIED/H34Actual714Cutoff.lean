import H34AnchorLoops
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

theorem h34_alt_direct_group (n : Nat) :
    h34Group.run h34Group.start (h3aUGZero n).pairs=0 ∧
    h34Group.run h34Group.start (h3aVGZero n).pairs=0 := by
  have h4u : 4∉(h3aUGZero n).pairs := by simp [h3aUGZero,h3aInGZero]
  have h4v : 4∉(h3aVGZero n).pairs := by simp [h3aVGZero,h3aOutGZero]
  constructor
  · rw [h34_run,h3a_group_uGZero,h4_group_unmarked _ _ h4u]
    decide
  · rw [h34_run,h3a_group_vGZero,h4_group_unmarked _ _ h4v]
    decide

/-- Known original alternate group00 family directly reaches the
    denied compact target, with both original parity choices. -/
theorem h34_alt_direct_edge (r : Fin 2) :
    ∀ B, ActionTailEdge h34Group B (h3iAlt,r,0)
      (h3aDeniedZero,cellParity r h3iAlt.2 h3aDeniedZero.2,0) := by
  have hlen : ∀ n, n≤(h3aUGZero n).pairs.length := by
    intro n
    rw [h3a_lenGZero]
    omega
  apply cofinal_family_signature_edge h34Group _ _ _ _ h3a_familyGZero hlen r 0 0
  intro B
  obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 3 r.val B (by decide) r.isLt
  refine ⟨n,hn,?_⟩
  change (parityOf (h3aUGZero n).pairs.length,h34Group.run h34Group.start (h3aUGZero n).pairs,
    h34Group.run h34Group.start (h3aVGZero n).pairs)=(r,0,0)
  rw [(h34_alt_direct_group n).1,(h34_alt_direct_group n).2]
  have he : parityOf (h3aUGZero n).pairs.length=r := by
    apply Fin.ext
    change (h3aUGZero n).pairs.length%2=r.val
    rwa [h3a_lenGZero]
  rw [he]

theorem h34_denied_pointwise (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (r : Fin 2) (g : Fin 4) :
    ActionFiberRejected h34Group M B h3aDeniedZero r g := by
  intro u hu hq huc _ _ ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  exact Bool.false_ne_true (h3a_denied_full_zero.symm.trans
    (long_allowed hcProfile M B h3aDeniedZero hsub ⟨u,hu,hq,huc,ha⟩))

/-- The two exact original links form a finite backward tail path.
    ALL four product-memory states of this selected predecessor, and
    both parities, are rejected at the original factoring cutoff B. -/
theorem h34_pred_pointwise (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h34Group M B) (r : Fin 2) (g : Fin 4) :
    ActionFiberRejected h34Group M B h3iPred r g := by
  let r' := cellParity r h3iPred.2 h3iAlt.2
  let r'' := cellParity r' h3iAlt.2 h3aDeniedZero.2
  have he0 := h34Pred_all_states r g 0 B
  have he1 := h34_alt_direct_edge r' B
  have hp : ActionTailPath h34Group B (h3iPred,r,g) (h3aDeniedZero,r'',0) :=
    .cons he0 (.cons he1 (.refl _))
  exact action_reject_back_path h34Group M B hc hs hobs hp
    (h34_denied_pointwise M B hc hsafe hs r'' 0)

theorem actual714_h34_state : h34Group.run h34Group.start (actualWord 714).pairs=3 := by
  rw [h34_run,actual714_signature.2.2.2,actual714_h4_state]
  decide

/-- The exact actual t714 occurrence now refutes even the augmented
    FOUR-state mark3-and-mark4 observer factoring at cutoff B≤154.
    Not an unrestricted DFA statement or an assertion for larger B. -/
theorem no_original_hc_mark34_cutoff154 (M : DFA J) (B : Nat) (hB : B≤154)
    (hobs : TailActionRefines h34Group M B) : Closed M → Safe M → ¬ M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  have hlen : B≤(actualWord 714).pairs.length := by rw [actual714_signature.1]; exact hB
  have hpar : (actualWord 714).pairs.length%2=(0 : Fin 2).val := by rw [actual714_signature.1]; decide
  exact h34_pred_pointwise M B hc hsafe hs hobs 0 3
    (actualWord 714) hlen actual714_signature.2.1 actual714_signature.2.2.1 hpar actual714_h34_state
    (actual_accepts_every M hc hs 714)

#print axioms h34_alt_direct_group
#print axioms h34_alt_direct_edge
#print axioms h34_denied_pointwise
#print axioms h34_pred_pointwise
#print axioms actual714_h34_state
#print axioms no_original_hc_mark34_cutoff154
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
