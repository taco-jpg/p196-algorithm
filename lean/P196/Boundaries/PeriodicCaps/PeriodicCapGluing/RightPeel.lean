import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Rotation

/-! Converse to the existing right-cap extension lemma, with the same
normalization and boundary hypotheses. This is a local physical cap statement.
The spatial-three prefix forcing certificate is a separate obligation. -/
namespace PeriodicCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem right_accept_peel (f : CapFrame) (B Z : List Nat)
    (a cL cL' cR lowA highA highNew vOld vNew : Nat)
    (hsum : f.highLeft0.length + f.highRight0.length = 1)
    (htarget : f.targetLeft.length + f.targetRight.length = 1)
    (hL : (a+cL')/10 = cL) (hld : (a+cL')%10 = lowA)
    (hR : exitCarry B.reverse f.highIn = cR)
    (hhd : (a+cR)%10 = highA)
    (hboundary : lowA + (if f.highLeft0.length = 0 then highA else highNew) =
      (if f.targetLeft.length = 0 then vOld else vNew))
    (h : Accept (rightFrame f cL' highNew vNew) (a::B) (vOld::Z)) :
    Accept (rightFrame f cL highA vOld) B Z := by
  have he := (normalize_cons B a cL' f.highIn cL cR lowA highA hL hld hR hhd).2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact h.1 x (List.mem_cons_of_mem a hx)
  · simp only [rightFrame, ite_self]
  · have hw := h.2.2.1
    rw [right_window_extend f B a cL cL' cR lowA highA highNew vOld vNew
      hsum hL hld hR hhd, hboundary] at hw
    by_cases ht : f.targetLeft.length = 0
    · simpa only [rightFrame, ht, if_pos, List.replicate_zero,
        List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] using hw
    · have hl : f.targetLeft.length = 1 := by omega
      simpa only [rightFrame, ht, hl, if_neg, Nat.one_ne_zero, ite_false,
        List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append, List.append_assoc, List.cons.injEq, true_and] using hw
  · simpa only [rightFrame, he] using h.2.2.2

#print axioms right_accept_peel
end PeriodicCapGluing

