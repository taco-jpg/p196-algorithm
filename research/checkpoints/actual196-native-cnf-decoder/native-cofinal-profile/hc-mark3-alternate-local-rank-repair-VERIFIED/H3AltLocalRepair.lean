import H3AltRankBounds
import H3AltPathCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {J : Nat}

theorem h3a_source_allowed : allowed compact (cellProject hcProjO h3iAlt)=true := by decide +kernel
theorem h3a_old_rank_values : ∀ r : Fin 2,
  hcMinRankP h3iAlt r=1 ∧ hcMinRankP h3aDeniedZero r=0 ∧ hcMinRankP h3aCell1 r=3 ∧
    hcMinRankP h3aCell2 r=2 ∧ hcMinRankP h3aDeniedOne r=0 := by decide +kernel

/-- For this distinct marked source, if all downstream old ranks
    remain unchanged, the exact minimum possible local rank is four.
    Necessity: every full target old rank≥3. Sufficiency: an exact
    cofinal full-HC witness to group1, old rank3, both parities. -/
theorem h3a_minimal_local_raise (r : Fin 2) (k : Nat) :
    (∃ y g', H3RFullEdge h3iAlt y r 1 g' ∧
      hcMinRankP y (cellParity r h3iAlt.2 y.2)<k) ↔ 4≤k := by
  constructor
  · intro h
    obtain ⟨y,g',he,hr⟩ := h
    have h3 := h3a_target_rank_ge3 y r g' he
    omega
  · intro hk
    refine ⟨h3aCell1,1,h3a_edgeGOne r,?_⟩
    rw [(h3a_old_rank_values _).2.2.1]
    omega

/-- A second SPARSE LOCAL patch, preserving the first marked repair;
    not asserted to satisfy all incoming/global obligations. -/
def h3aRank (x : FinalCell HCStates) (r g : Fin 2) : Nat :=
  if x=h3iAlt ∧ g=1 then 4 else h3rRank x r g

theorem h3a_repaired_rank_values : ∀ r : Fin 2,
    h3aRank h3iAlt r 0=1 ∧ h3aRank h3iAlt r 1=4 ∧
    h3aRank h3aDeniedZero r 0=0 ∧ h3aRank h3aCell1 r 1=3 ∧
    h3aRank h3aCell2 r 0=2 ∧ h3aRank h3aDeniedOne r 0=0 := by decide +kernel

theorem h3a_parities : ∀ r : Fin 2,
    cellParity r h3iAlt.2 h3aDeniedZero.2=r ∧ cellParity r h3iAlt.2 h3aCell1.2=r ∧
    cellParity r h3aCell1.2 h3aCell2.2=r ∧ cellParity r h3aCell2.2 h3aDeniedOne.2=r := by decide

theorem h3a_denied_full_zero : allowed hcProfile h3aDeniedZero=false := by decide +kernel
theorem h3a_denied_full_one : allowed hcProfile h3aDeniedOne=false := by decide +kernel

/-- Both local group-state fibers are repaired with actual full-HC
    cofinal paths to denied cells; g0 directly, g1 by three edges.
    All intermediate group states and physical parities are explicit. -/
theorem h3a_local_paths (r : Fin 2) :
    (H3RFullEdge h3iAlt h3aDeniedZero r 0 0 ∧ h3aRank h3aDeniedZero r 0<h3aRank h3iAlt r 0) ∧
    (H3RFullEdge h3iAlt h3aCell1 r 1 1 ∧ h3aRank h3aCell1 r 1<h3aRank h3iAlt r 1) ∧
    (H3RFullEdge h3aCell1 h3aCell2 r 1 0 ∧ h3aRank h3aCell2 r 0<h3aRank h3aCell1 r 1) ∧
    (H3RFullEdge h3aCell2 h3aDeniedOne r 0 0 ∧ h3aRank h3aDeniedOne r 0<h3aRank h3aCell2 r 0) := by
  refine ⟨⟨h3a_edgeGZero r,?_⟩,⟨h3a_edgeGOne r,?_⟩,⟨h3a_edgeNext r,?_⟩,⟨h3a_edgeDenied r,?_⟩⟩
  · rw [(h3a_repaired_rank_values r).2.2.1,(h3a_repaired_rank_values r).1]; decide
  · rw [(h3a_repaired_rank_values r).2.2.2.1,(h3a_repaired_rank_values r).2.1]; decide
  · rw [(h3a_repaired_rank_values r).2.2.2.2.1,(h3a_repaired_rank_values r).2.2.2.1]; decide
  · rw [(h3a_repaired_rank_values r).2.2.2.2.2,(h3a_repaired_rank_values r).2.2.2.2.1]; decide

theorem h3a_pred_rank : ∀ r g : Fin 2, h3aRank h3iPred r g=2 := by decide +kernel

/-- One-hop sensitivity to the SECOND local patch: the prior
    alternate predecessor edge remains strictly decreasing for
    g0 (2→1), but not g1 (2→4). To retain that SAME g1 edge now
    requires rank≥5; no claim that a different outgoing edge
    cannot cover the predecessor. -/
theorem h3a_predecessor_sensitivity (r : Fin 2) :
    (H3RFullEdge h3iPred h3iAlt r 0 0 ∧ h3aRank h3iAlt r 0<h3aRank h3iPred r 0) ∧
    (H3RFullEdge h3iPred h3iAlt r 1 1 ∧ ¬ h3aRank h3iAlt r 1<h3aRank h3iPred r 1) ∧
    ∀ k, h3aRank h3iAlt r 1<k ↔ 5≤k := by
  refine ⟨⟨h3i_alternate_all r 0,?_⟩,⟨h3i_alternate_all r 1,?_⟩,?_⟩
  · rw [(h3a_repaired_rank_values r).1,h3a_pred_rank]; decide
  · rw [(h3a_repaired_rank_values r).2.1,h3a_pred_rank]; decide
  · intro k; rw [(h3a_repaired_rank_values r).2.1]; omega

theorem h3a_denied_no_cofinal_accept (M : DFA J) (x : FinalCell HCStates) (r g : Fin 2)
    (hsub : Includes M hcProfile) (hd : allowed hcProfile x=false) :
    ¬ CofinalActionAccept h3Group M x r g := by
  intro ha
  obtain ⟨u,⟨hu,hq,huc,_⟩,_,_,hacc⟩ := ha 0
  exact Bool.false_ne_true (hd.symm.trans
    (long_allowed hcProfile M 0 x hsub ⟨u,hu,hq,huc,hacc⟩))

/-- Real local exclusion expansion: BOTH cofinally physical group
    fibers of the alternate target are impossible as cofinally
    accepted fibers under eventual HC+actual group+parity factoring,
    with original Closed, Safe, seed. No unproved global action
    rank-cover hypothesis is used. -/
theorem h3a_alt_not_cofinal_accept (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B) (r g : Fin 2) :
    ¬ CofinalActionAccept h3Group M h3iAlt r g := by
  intro ha
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  have hg : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases hg with rfl|rfl
  · have h := h3r_advance_accept M B hc hs hobs ha (h3a_edgeGZero r)
    rw [(h3a_parities r).1] at h
    exact h3a_denied_no_cofinal_accept M h3aDeniedZero r 0 hsub h3a_denied_full_zero h
  · have h1 := h3r_advance_accept M B hc hs hobs ha (h3a_edgeGOne r)
    rw [(h3a_parities r).2.1] at h1
    have h2 := h3r_advance_accept M B hc hs hobs h1 (h3a_edgeNext r)
    rw [(h3a_parities r).2.2.1] at h2
    have h3 := h3r_advance_accept M B hc hs hobs h2 (h3a_edgeDenied r)
    rw [(h3a_parities r).2.2.2] at h3
    exact h3a_denied_no_cofinal_accept M h3aDeniedOne r 0 hsub h3a_denied_full_one h3

#print axioms h3a_source_allowed
#print axioms h3a_old_rank_values
#print axioms h3a_minimal_local_raise
#print axioms h3a_repaired_rank_values
#print axioms h3a_parities
#print axioms h3a_denied_full_zero
#print axioms h3a_denied_full_one
#print axioms h3a_local_paths
#print axioms h3a_pred_rank
#print axioms h3a_predecessor_sensitivity
#print axioms h3a_denied_no_cofinal_accept
#print axioms h3a_alt_not_cofinal_accept
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
