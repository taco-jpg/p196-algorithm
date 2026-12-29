import H3AltLocalRepair
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {J K : Nat}

/-- A third local patch, preserving both old patches. No global cover claim. -/
def h3pRank (x : FinalCell HCStates) (r g : Fin 2) : Nat :=
  if x=h3iPred ∧ g=1 then 5 else h3aRank x r g

theorem h3p_pred_values (r : Fin 2) :
    h3pRank h3iPred r 0=2 ∧ h3pRank h3iPred r 1=5 := by
  constructor
  · rw [h3pRank,if_neg (by decide),h3a_pred_rank]
  · rw [h3pRank,if_pos ⟨rfl,rfl⟩]

theorem h3p_alt_values (r : Fin 2) :
    h3pRank h3iAlt r 0=1 ∧ h3pRank h3iAlt r 1=4 := by
  constructor
  · rw [h3pRank,if_neg (by decide),(h3a_repaired_rank_values r).1]
  · rw [h3pRank,if_neg (by decide),(h3a_repaired_rank_values r).2.1]

/-- Exact original alternative edge for both predecessor group fibers is
    strictly descending again after the third patch: 2→1 and 5→4. -/
theorem h3p_alternate_repaired (r g : Fin 2) :
    H3RFullEdge h3iPred h3iAlt r g g ∧
    h3pRank h3iAlt (cellParity r h3iPred.2 h3iAlt.2) g < h3pRank h3iPred r g := by
  refine ⟨h3i_alternate_all r g,?_⟩
  rw [(h3i_parities r).2]
  have hg : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases hg with rfl|rfl
  · rw [(h3p_pred_values r).1,(h3p_alt_values r).1]; decide
  · rw [(h3p_pred_values r).2,(h3p_alt_values r).2]; decide

/-- If using either of two checked edges, the exact minimum local
    predecessor rank for group1 is 5. This is not a lower bound
    against every possible outgoing original Link. -/
theorem h3p_two_edge_threshold (r : Fin 2) (k : Nat) :
    (h3pRank h3iAlt r 1 < k ∨ h3pRank h3X r 1 < k) ↔ 5≤k := by
  have hx : h3pRank h3X r 1 = 7 := by
    rw [h3pRank,if_neg (by decide),h3aRank,if_neg (by decide),(h3i_repaired_ranks r 1).2.2]
  rw [(h3p_alt_values r).2,hx]
  omega

/-- Cofinal physical realizability and cofinal acceptance exclusion
    imply pointwise rejection at the original factoring threshold B,
    even for a word not assumed physically reconstructible. -/
theorem action_pointwise_reject (G : DFA K) (M : DFA J) (B : Nat)
    (hobs : TailActionRefines G M B) (x : FinalCell HCStates)
    (r : Fin 2) (g : Fin K) (hp : CofinalActionPhys G x r g)
    (hn : ¬ CofinalActionAccept G M x r g)
    (u : Word) (hu : B≤u.pairs.length)
    (hq : hcProfile.run hcProfile.start u.pairs=x.1)
    (huc : u.center=slotCenter x.2.val)
    (hur : u.pairs.length%2=r.val) (hug : G.run G.start u.pairs=g) :
    ¬ M.accepts u := by
  intro ha
  apply hn
  intro D
  obtain ⟨v,⟨hv,hvq,hvc,hw⟩,hvr,hvg⟩ := hp (max B D)
  have hvAcc := (hobs u v hu (Nat.le_trans (Nat.le_max_left B D) hv)
    (hq.trans hvq.symm) (huc.trans hvc.symm) (hur.trans hvr.symm) (hug.trans hvg.symm)).1 ha
  exact ⟨v,⟨Nat.le_trans (Nat.le_max_right B D) hv,hvq,hvc,hw⟩,hvr,hvg,hvAcc⟩

/-- The alternate marked source and its predecessor have NO accepted
    words beyond B, with no physical assumption on those words.
    Both group bits and both parities are included. -/
theorem h3p_pred_alt_pointwise_reject (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B)
    (x : FinalCell HCStates) (hx : x=h3iPred ∨ x=h3iAlt)
    (u : Word) (hu : B≤u.pairs.length)
    (hq : hcProfile.run hcProfile.start u.pairs=x.1)
    (huc : u.center=slotCenter x.2.val) : ¬ M.accepts u := by
  let r := parityOf u.pairs.length
  let g := h3Group.run h3Group.start u.pairs
  rcases hx with rfl|rfl
  · exact action_pointwise_reject h3Group M B hobs _ r g (h3i_pred_cofinal r g)
      (h3i_predecessor_not_cofinal_accept M B hc hsafe hs hobs r g) u hu hq huc rfl rfl
  · exact action_pointwise_reject h3Group M B hobs _ r g (h3i_alt_cofinal r g)
      (h3a_alt_not_cofinal_accept M B hc hsafe hs hobs r g) u hu hq huc rfl rfl

#print axioms h3pRank
#print axioms h3p_pred_values
#print axioms h3p_alt_values
#print axioms h3p_alternate_repaired
#print axioms h3p_two_edge_threshold
#print axioms action_pointwise_reject
#print axioms h3p_pred_alt_pointwise_reject
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
