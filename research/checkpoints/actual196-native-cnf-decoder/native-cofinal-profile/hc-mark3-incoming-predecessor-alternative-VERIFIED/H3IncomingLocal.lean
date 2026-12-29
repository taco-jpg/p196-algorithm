import H3IncomingFamilies
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Zero is identity in the ACTUAL h3Group, so insertion at this
    exact position preserves group action for every repeat count. -/
theorem h3i_group_zero_insert (xs ys : List Nat) (n : Nat) :
    h3Group.run h3Group.start ((xs++List.replicate n 0)++ys)=
      h3Group.run h3Group.start (xs++ys) := by
  simp only [DFA.run_append]
  rw [h3_group_unmarked (List.replicate n 0) _ (by simp)]

theorem h3i_group_uInOne (n : Nat) : h3Group.run h3Group.start (h3iUInOne n).pairs=1 := by
  unfold h3iUInOne h3iInInOne
  rw [h3i_group_zero_insert]; decide
theorem h3i_group_vInOne (n : Nat) : h3Group.run h3Group.start (h3iVInOne n).pairs=1 := by
  unfold h3iVInOne h3iOutInOne
  rw [h3i_group_zero_insert]; decide
theorem h3i_lenInOne (n : Nat) : (h3iUInOne n).pairs.length=5+n := by
  simp [h3iUInOne,h3iInInOne] <;> omega
theorem h3i_group_uInZero (n : Nat) : h3Group.run h3Group.start (h3iUInZero n).pairs=0 := by
  unfold h3iUInZero h3iInInZero
  rw [h3i_group_zero_insert]; decide
theorem h3i_group_vInZero (n : Nat) : h3Group.run h3Group.start (h3iVInZero n).pairs=1 := by
  unfold h3iVInZero h3iOutInZero
  rw [h3i_group_zero_insert]; decide
theorem h3i_lenInZero (n : Nat) : (h3iUInZero n).pairs.length=6+n := by
  simp [h3iUInZero,h3iInInZero] <;> omega
theorem h3i_group_uAltOne (n : Nat) : h3Group.run h3Group.start (h3iUAltOne n).pairs=1 := by
  unfold h3iUAltOne h3iInAltOne
  rw [h3i_group_zero_insert]; decide
theorem h3i_group_vAltOne (n : Nat) : h3Group.run h3Group.start (h3iVAltOne n).pairs=1 := by
  unfold h3iVAltOne h3iOutAltOne
  rw [h3i_group_zero_insert]; decide
theorem h3i_lenAltOne (n : Nat) : (h3iUAltOne n).pairs.length=5+n := by
  simp [h3iUAltOne,h3iInAltOne] <;> omega
theorem h3i_group_uAltZero (n : Nat) : h3Group.run h3Group.start (h3iUAltZero n).pairs=0 := by
  unfold h3iUAltZero h3iInAltZero
  rw [h3i_group_zero_insert]; decide
theorem h3i_group_vAltZero (n : Nat) : h3Group.run h3Group.start (h3iVAltZero n).pairs=0 := by
  unfold h3iVAltZero h3iOutAltZero
  rw [h3i_group_zero_insert]; decide
theorem h3i_lenAltZero (n : Nat) : (h3iUAltZero n).pairs.length=5+n := by
  simp [h3iUAltZero,h3iInAltZero] <;> omega

/-- Both source group states and both width parities have an original
    cofinal incoming edge to the marked repaired fiber. -/
theorem h3i_incoming_all (r g : Fin 2) :
    H3RFullEdge h3iPred h3X r g 1 := by
  have h : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases h with rfl|rfl
  · exact h3r_unit_cofinal _ _ _ _ r _ _ 6 h3i_familyInZero h3i_group_uInZero h3i_group_vInZero h3i_lenInZero
  · exact h3r_unit_cofinal _ _ _ _ r _ _ 5 h3i_familyInOne h3i_group_uInOne h3i_group_vInOne h3i_lenInOne

/-- The SAME source fibers also have exact alternative cofinal edges
    to a distinct unchanged rank-one full-HC target. The target group
    state equals the source group state, in both cases. -/
theorem h3i_alternate_all (r g : Fin 2) :
    H3RFullEdge h3iPred h3iAlt r g g := by
  have h : g=0 ∨ g=1 := by have := g.isLt; omega
  rcases h with rfl|rfl
  · exact h3r_unit_cofinal _ _ _ _ r _ _ 5 h3i_familyAltZero h3i_group_uAltZero h3i_group_vAltZero h3i_lenAltZero
  · exact h3r_unit_cofinal _ _ _ _ r _ _ 5 h3i_familyAltOne h3i_group_uAltOne h3i_group_vAltOne h3i_lenAltOne

theorem h3i_pred_packed : h3iPred.1=hcPack 70 11 51 := by decide
theorem h3i_alt_packed : h3iAlt.1=hcPack 73 13 2 := by decide
theorem h3i_pred_allowed : allowed compact (cellProject hcProjO h3iPred)=true := by decide +kernel

theorem h3i_old_ranks : ∀ r : Fin 2,
    hcMinRankP h3iPred r=2 ∧ hcMinRankP h3iAlt r=1 := by decide +kernel

theorem h3i_repaired_ranks : ∀ (r g : Fin 2),
    h3rRank h3iPred r g=2 ∧ h3rRank h3iAlt r g=1 ∧ h3rRank h3X r 1=7 := by decide +kernel

theorem h3i_parities : ∀ r : Fin 2,
    cellParity r h3iPred.2 h3X.2=r ∧ cellParity r h3iPred.2 h3iAlt.2=r := by decide

/-- Precisely the incoming edge inequality that breaks: every
    physically cofinal predecessor group-state/parity fiber has
    an old strict 2→1 edge to marked h3X, but after sparse repair
    the SAME original edge is 2→7 and is no longer descending. -/
theorem h3i_incoming_broken (r g : Fin 2) :
    H3RFullEdge h3iPred h3X r g 1 ∧
    hcMinRankP h3X (cellParity r h3iPred.2 h3X.2)<hcMinRankP h3iPred r ∧
    ¬ h3rRank h3X (cellParity r h3iPred.2 h3X.2) 1<h3rRank h3iPred r g := by
  refine ⟨h3i_incoming_all r g,?_,?_⟩
  · rw [h3_rank_one,(h3i_old_ranks r).1]; decide
  · rw [(h3i_repaired_ranks _ g).2.2,(h3i_repaired_ranks r g).1]; decide

/-- Exact edge-retention threshold, NOT a globally forced rank
    increase. If these particular incoming edges are retained,
    while repaired target rank7 is fixed, predecessor rank≥8
    is necessary and sufficient for strict inequality. -/
theorem h3i_retention_threshold (r : Fin 2) (k : Nat) :
    h3rRank h3X (cellParity r h3iPred.2 h3X.2) 1<k ↔ 8≤k := by
  rw [(h3i_repaired_ranks _ 0).2.2]
  omega

/-- No predecessor rank increase is REQUIRED for this source's
    existential local descent obligation: every actual fiber has
    an alternate strict 2→1 original edge, unmodified by the patch. -/
theorem h3i_alternate_descends (r g : Fin 2) :
    H3RFullEdge h3iPred h3iAlt r g g ∧
      h3rRank h3iAlt (cellParity r h3iPred.2 h3iAlt.2) g<h3rRank h3iPred r g := by
  refine ⟨h3i_alternate_all r g,?_⟩
  rw [(h3i_repaired_ranks _ g).2.1,(h3i_repaired_ranks r g).1]; decide

theorem h3i_pred_cofinal (r g : Fin 2) : CofinalActionPhys h3Group h3iPred r g :=
  h3r_edge_source_cofinal (h3i_incoming_all r g)

theorem h3i_alt_cofinal (r g : Fin 2) : CofinalActionPhys h3Group h3iAlt r g := by
  have h := h3r_edge_target_cofinal (h3i_alternate_all r g)
  rw [(h3i_parities r).2] at h
  exact h

/-- Back-propagate the already checked local marked-fiber exclusion
    by this ONE incoming original edge. This does not require keeping
    the broken edge in a rank cover at all, and it does not assume
    any globally repaired group-specific rank. -/
theorem h3i_predecessor_not_cofinal_accept (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B) (r g : Fin 2) :
    ¬ CofinalActionAccept h3Group M h3iPred r g := by
  intro ha
  have h := h3r_advance_accept M B hc hs hobs ha (h3i_incoming_all r g)
  exact h3r_marked_fiber_not_cofinal_accept M B hc hsafe hs hobs _ h

#print axioms h3i_group_zero_insert
#print axioms h3i_group_uInOne
#print axioms h3i_group_vInOne
#print axioms h3i_lenInOne
#print axioms h3i_group_uInZero
#print axioms h3i_group_vInZero
#print axioms h3i_lenInZero
#print axioms h3i_group_uAltOne
#print axioms h3i_group_vAltOne
#print axioms h3i_lenAltOne
#print axioms h3i_group_uAltZero
#print axioms h3i_group_vAltZero
#print axioms h3i_lenAltZero
#print axioms h3i_incoming_all
#print axioms h3i_alternate_all
#print axioms h3i_pred_packed
#print axioms h3i_alt_packed
#print axioms h3i_pred_allowed
#print axioms h3i_old_ranks
#print axioms h3i_repaired_ranks
#print axioms h3i_parities
#print axioms h3i_incoming_broken
#print axioms h3i_retention_threshold
#print axioms h3i_alternate_descends
#print axioms h3i_pred_cofinal
#print axioms h3i_alt_cofinal
#print axioms h3i_predecessor_not_cofinal_accept
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
