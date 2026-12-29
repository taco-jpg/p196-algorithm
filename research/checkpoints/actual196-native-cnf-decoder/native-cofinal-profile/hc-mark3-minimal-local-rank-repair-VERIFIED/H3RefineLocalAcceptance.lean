import H3RefineLocalRank
import HCActionDescent
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Direct propagation through one exact full-HC cofinal group edge.
    Both source and target action state are fixed in the witnesses.
    No unproved global cover condition is used. -/
theorem h3r_advance_accept (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (hobs : TailActionRefines h3Group M B)
    {x y : FinalCell HCStates} {r g g' : Fin 2}
    (ha : CofinalActionAccept h3Group M x r g)
    (he : H3RFullEdge x y r g g') :
    CofinalActionAccept h3Group M y (cellParity r x.2 y.2) g' := by
  obtain ⟨a,⟨hal,haq,hac,_⟩,har,hag,hacc⟩ := ha B
  intro D
  obtain ⟨u,v,hl,hu,hv,huq,huc,hvq,hvc,hur,hvr,hug,hvg⟩ := he (max B D)
  have huacc := (hobs a u hal (Nat.le_trans (Nat.le_max_left B D) hu)
    (haq.trans huq.symm) (hac.trans huc.symm) (har.trans hur.symm) (hag.trans hug.symm)).1 hacc
  have hvacc := ((image_inclusion M).2 ⟨hc,hs⟩) _ ((exact_image M _).2 (Or.inr ⟨u,huacc,hl⟩))
  obtain ⟨w,hw⟩ := next_link_exists hl
  exact ⟨v,⟨Nat.le_trans (Nat.le_max_right B D) hv,hvq,hvc,w,hw⟩,hvr,hvg,hvacc⟩

theorem h3r_path_accept (M : DFA J) (B : Nat)
    (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩) (hobs : TailActionRefines h3Group M B)
    {a b : H3RVertex} (h : H3RLocalPath a b)
    (ha : CofinalActionAccept h3Group M (h3rStageCell a.1) a.2 (h3rStageGroup a.1)) :
    CofinalActionAccept h3Group M (h3rStageCell b.1) b.2 (h3rStageGroup b.1) := by
  induction h with
  | start => exact ha
  | more hp he ih =>
    obtain ⟨hpar,he',_⟩ := h3r_local_edge_sound he
    rw [hpar]
    exact h3r_advance_accept M B hc hs hobs ih he'

theorem h3r_denied_full : allowed hcProfile h3rCell5=false := by decide +kernel

/-- The particular previously blocked marked source fiber is now
    excluded from any cofinal accepted language factoring through
    HC+actual group state+parity, without assuming HCActionCover.
    This is local; no claim actual 196 has a cofinal visit here or
    that all other fibers admit repairs. -/
theorem h3r_marked_fiber_not_cofinal_accept (M : DFA J) (B : Nat)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines h3Group M B) (r : Fin 2) :
    ¬ CofinalActionAccept h3Group M h3X r 1 := by
  intro ha
  have hpath := (h3r_path_to_denied r).1
  have ha' := h3r_path_accept M B hc hs hobs hpath ha
  obtain ⟨u,⟨hu,hq,huc,_⟩,_,_,hacc⟩ := ha' 0
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hsafe' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  have hsub : Includes M hcProfile := fun w hw => (join_accepts fullProfile c2Min w).2
    ((join_accepts compact fullHead29 w).2 ((compact_language w).2 ((learner_maximal M).1 hsafe' w hw)))
  exact Bool.false_ne_true (h3r_denied_full.symm.trans
    (long_allowed hcProfile M 0 h3rCell5 hsub ⟨u,hu,hq,huc,hacc⟩))

#print axioms h3r_advance_accept
#print axioms h3r_path_accept
#print axioms h3r_denied_full
#print axioms h3r_marked_fiber_not_cofinal_accept
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
